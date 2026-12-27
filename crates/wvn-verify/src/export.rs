//! Signed, repository-filtered portable bundle export (PS-WIRE-REL-01).

use std::fs::File;
use std::io::{self, BufReader, BufWriter, Read, Seek, Write};
use std::path::Path;

use wvn_cas::{BUNDLE_MAGIC, ZstdCodec, local::StagedFile, visit_bundle_meta_pages};
use wvn_core::{
    BoundedSqlInt, CborValue as V, CoreError, Digest, FixedUlid, HashAlg, PqcSigner, PqcVerifier,
    Result, SegmentId, bounds::MAX_JOURNAL_FRAME_BYTES, cbor_encode, domains,
};
use wvn_kernel::{
    JournalReplayState, SignedJournalFrame, compute_disclosed_entry_commitments,
    parse_log_entry_envelope,
};

use crate::{
    BundleVerificationReport,
    spool::SpoolDirGuard,
    store::{discover_pack_files, read_journal_frame},
    verify_portable_bundle_reader, verify_store_directory,
};

/// Out-of-band anchors and identity for a single export.
#[derive(Debug)]
pub struct BundleExport<'a> {
    pub genesis: &'a Digest,
    pub expected_tip: Option<&'a Digest>,
    pub repo: Option<&'a SegmentId>,
    pub bundle_id: FixedUlid,
    pub exported_at_ms: BoundedSqlInt,
}

fn io_error(error: io::Error) -> CoreError {
    CoreError::InvalidBundle(format!("export I/O: {error}"))
}

fn record(out: &mut impl Write, bytes: &[u8]) -> Result<()> {
    if bytes.is_empty() || bytes.len() > MAX_JOURNAL_FRAME_BYTES {
        return Err(CoreError::InvalidBundle(
            "invalid export record width".into(),
        ));
    }
    out.write_all(&(bytes.len() as u32).to_be_bytes())
        .map_err(io_error)?;
    out.write_all(bytes).map_err(io_error)
}

fn project_frame(
    raw: &[u8],
    state: &JournalReplayState,
    index: usize,
    filter: Option<&str>,
) -> Result<Vec<u8>> {
    let frame = SignedJournalFrame::decode_on_disk(raw)?;
    if frame.frame_digest() != state.frame_digests[index]
        || frame.header.ordinal.get() != index as u64
    {
        return Err(CoreError::InvalidFrame(
            "journal changed during export".into(),
        ));
    }
    let mut slots = Vec::with_capacity(frame.entries.len());
    for (i, entry) in frame.entries.into_iter().enumerate() {
        let (scope, _, _) = parse_log_entry_envelope(&entry)?;
        let slot = if filter.is_none() || scope.is_none() || scope == filter {
            V::Array(vec![V::Uint(0), entry])
        } else {
            // Derive both salted commitments using the original ordinal and
            // slot. The foreign name and its seed never enter the export.
            let (tag, body, _) = compute_disclosed_entry_commitments(
                frame.header.frame_alg(),
                index as u64,
                i as u16,
                &entry,
                &state.repo_seeds,
            )?;
            V::Array(vec![
                V::Uint(1),
                V::Array(vec![tag.to_cbor(), body.to_cbor()]),
            ])
        };
        slots.push(slot);
    }
    cbor_encode(&V::Array(vec![
        V::Bytes(frame.header_cbor),
        frame.writer_key_id.to_cbor(),
        frame.writer_sig.to_cbor(),
        V::Array(slots),
    ]))
}

impl BundleExport<'_> {
    /// Verify the source, sign its selected view, then verify the exact bytes
    /// on disk before publishing the destination without replacing a file.
    pub fn export(
        &self,
        root: &Path,
        destination: &Path,
        signer: &dyn PqcSigner,
        verifier: &dyn PqcVerifier,
        codec: Option<&dyn ZstdCodec>,
    ) -> Result<BundleVerificationReport> {
        if destination.try_exists().map_err(io_error)? {
            return Err(CoreError::InvalidBundle(
                "export destination already exists".into(),
            ));
        }
        let source =
            verify_store_directory(root, self.genesis, self.expected_tip, verifier, codec)?;
        let filter = self.repo.map(SegmentId::as_str);
        if filter.is_some_and(|r| !source.state.repos.contains(r)) {
            return Err(CoreError::InvalidBundle("unknown filter repository".into()));
        }
        let mut staged = StagedFile::new(destination).map_err(io_error)?;
        {
            let mut out = BufWriter::new(staged.file());
            self.write(root, &source.state, signer, verifier, &mut out)?;
            out.flush().map_err(io_error)?;
        }
        let len = source.journal_len;
        let tip = source.tip_frame_digest;
        drop(source.state);
        staged.file().rewind().map_err(io_error)?;
        let report = verify_portable_bundle_reader(
            BufReader::new(staged.file()),
            self.genesis,
            Some(&tip),
            verifier,
            codec,
        )?;
        if report.manifest.manifest.filter_repo.as_ref() != self.repo
            || report.journal_len != len
            || root
                .join("journal")
                .join(format!("{len}.cbor"))
                .try_exists()
                .map_err(io_error)?
        {
            return Err(CoreError::InvalidBundle(
                "export cut changed before publication".into(),
            ));
        }
        staged.publish().map_err(io_error)?;
        Ok(report)
    }

    fn write(
        &self,
        root: &Path,
        state: &JournalReplayState,
        signer: &dyn PqcSigner,
        verifier: &dyn PqcVerifier,
        out: &mut impl Write,
    ) -> Result<()> {
        let filter = self.repo.map(SegmentId::as_str);
        let signer_id = state
            .identity
            .keys
            .iter()
            .find_map(|(id, key)| (key == signer.verifying_key()).then_some(id))
            .ok_or_else(|| CoreError::InvalidSignature("signer is not enrolled".into()))?;
        let packs = state.active_pack_metas(filter);
        let redacted = state
            .redacted_log
            .iter()
            .filter(|r| filter.is_none_or(|f| f == r.repo_id.as_str()));
        let retired = state
            .retired_refs
            .iter()
            .filter(|r| filter.is_none_or(|f| f == r.repo_id.as_str()));
        let mut digests = Vec::new();
        // Page hashes precede all pages in the signed manifest. Spool them
        // privately so only the current page needs to be in memory.
        let spool = SpoolDirGuard::create()?;
        let path = spool.0.join("pages");
        let mut pages = BufWriter::new(File::create_new(&path).map_err(io_error)?);
        visit_bundle_meta_pages(
            packs.iter().map(|p| p.to_cbor()),
            redacted.clone().map(|r| r.to_cbor()),
            retired.clone().map(|r| r.to_cbor()),
            HashAlg::Blake3_256,
            |bytes, digest| {
                digests.push(digest.to_cbor());
                record(&mut pages, &bytes)
            },
        )?;
        pages.flush().map_err(io_error)?;
        drop(pages);
        let tip = state
            .tip_frame_digest()
            .ok_or_else(|| CoreError::InvalidFrame("empty source".into()))?;
        let manifest = cbor_encode(&V::Array(vec![
            V::Uint(1),
            V::Text(self.bundle_id.as_str().to_owned()),
            filter.map_or(V::Null, |r| V::Text(r.to_owned())),
            V::Uint(self.exported_at_ms.get()),
            V::Uint(state.journal_len()),
            tip.to_cbor(),
            V::Uint(packs.len() as u64),
            V::Uint(redacted.count() as u64),
            V::Uint(retired.count() as u64),
            V::Array(digests),
        ]))?;
        let sig = signer.sign(domains::BUNDLE, &manifest)?;
        state
            .identity
            .verify_bundle_manifest_signer(filter, &manifest, signer_id, &sig, verifier)?;
        let signed = cbor_encode(&V::Array(vec![
            V::Bytes(manifest),
            signer_id.to_cbor(),
            sig.to_cbor(),
        ]))?;
        out.write_all(BUNDLE_MAGIC).map_err(io_error)?;
        record(out, &signed)?;
        io::copy(&mut File::open(path).map_err(io_error)?, out).map_err(io_error)?;
        for index in 0..state.frame_digests.len() {
            let raw = read_journal_frame(root, index as u64)?;
            record(out, &project_frame(&raw, state, index, filter)?)?;
        }
        let paths = discover_pack_files(root)?;
        for pack in packs {
            let path = paths
                .get(&pack.physical_key)
                .ok_or_else(|| CoreError::InvalidPack("pack disappeared during export".into()))?;
            let file = File::open(path).map_err(io_error)?;
            if file.metadata().map_err(io_error)?.len() != pack.pack_size_bytes {
                return Err(CoreError::InvalidPack(
                    "pack length changed during export".into(),
                ));
            }
            record(out, pack.physical_key.as_bytes())?;
            out.write_all(&pack.pack_size_bytes.to_be_bytes())
                .map_err(io_error)?;
            let n = io::copy(&mut file.take(pack.pack_size_bytes), out).map_err(io_error)?;
            if n != pack.pack_size_bytes {
                return Err(CoreError::InvalidPack(
                    "truncated pack during export".into(),
                ));
            }
        }
        Ok(())
    }
}
