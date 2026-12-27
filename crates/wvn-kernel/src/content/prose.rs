//! Byte-exact ProseGuard comparison of two historical file versions.

use super::{
    BlobRead, FlatFileInfo, MemberStore, PackCut, verify_blob_closure, verify_chunked_blob,
};
use std::collections::BTreeSet;
use wvn_cas::MemberKind;
use wvn_core::crypto::{Digest, HashAlg};
use wvn_core::error::{CoreError, Result};
use wvn_core::merge::{MarkdownSource, same_markdown_evidence};

struct ProseFile<'a> {
    store: &'a dyn MemberStore,
    repo: &'a str,
    ordinal: u64,
    cut: &'a PackCut<'a>,
    size: u64,
    // At most MAX_MANIFEST_CHUNKS entries, in increasing offset order.
    chunks: Vec<(u64, Digest, usize)>,
    cache_start: u64,
    cache: Vec<u8>,
}

impl MarkdownSource for ProseFile<'_> {
    fn bytes_at(&mut self, offset: u64) -> Result<&[u8]> {
        if offset == self.size {
            return Ok(&[]);
        }
        if offset > self.size {
            return Err(CoreError::BoundsViolation("Markdown offset past EOF"));
        }
        if offset < self.cache_start || offset - self.cache_start >= self.cache.len() as u64 {
            let end = self
                .chunks
                .partition_point(|(start, _, _)| *start <= offset);
            let (start, id, len) = self.chunks[..end]
                .last()
                .ok_or_else(|| CoreError::InvalidPack("missing verified Markdown chunk".into()))?;
            let bytes = self
                .store
                .resolve_member(
                    self.repo,
                    id.bytes(),
                    MemberKind::FastCdcChunk,
                    self.ordinal,
                    self.cut,
                    false,
                    false,
                )?
                .ok_or_else(|| {
                    CoreError::InvalidPack("verified Markdown chunk disappeared".into())
                })?;
            if bytes.len() != *len {
                return Err(CoreError::InvalidPack(
                    "Markdown chunk length changed".into(),
                ));
            }
            self.cache_start = *start;
            self.cache = bytes;
        }
        Ok(&self.cache[(offset - self.cache_start) as usize..])
    }
}

/// Compare regular files at a path already eligible for ProseGuard. An
/// absent prior file is an empty document. Check both complete closures
/// first because a later redaction can remove a chunk after an early mismatch.
pub fn prose_guard_matches(
    store: &dyn MemberStore,
    live_redacted: Option<&BTreeSet<Vec<u8>>>,
    repo: &str,
    alg: HashAlg,
    ordinal: u64,
    cut: &PackCut<'_>,
    files: (Option<&FlatFileInfo>, &FlatFileInfo),
) -> Result<bool> {
    if files.0.into_iter().chain([files.1]).any(|file| {
        file.executable || live_redacted.is_some_and(|s| s.contains(file.blob_id.bytes()))
    }) {
        return Ok(false);
    }
    let open = |file: Option<&FlatFileInfo>| -> Result<Option<ProseFile<'_>>> {
        let mut reader = ProseFile {
            store,
            repo,
            ordinal,
            cut,
            size: file.map_or(0, |f| f.size_bytes),
            chunks: Vec::new(),
            cache_start: 0,
            cache: Vec::new(),
        };
        let Some(file) = file else {
            // A new document must contain no protected blocks.
            return Ok(Some(reader));
        };
        if !file.is_chunked {
            let (_, bytes) = verify_blob_closure(
                store,
                live_redacted,
                repo,
                alg,
                &file.blob_id,
                &file.repr_id,
                false,
                file.size_bytes,
                ordinal,
                cut,
                true,
                false,
                BlobRead::Collect,
            )?;
            return Ok(bytes.map(|cache| ProseFile { cache, ..reader }));
        }

        let verified = verify_chunked_blob(
            store,
            live_redacted,
            repo,
            alg,
            &file.repr_id,
            Some((&file.blob_id, file.size_bytes)),
            ordinal,
            cut,
            true,
            false,
            BlobRead::Discard,
        )?;
        if !verified.complete {
            return Ok(None);
        }
        let mut start = 0;
        for (id, len) in verified.manifest.chunks {
            reader.chunks.push((start, id, len as usize));
            start += u64::from(len);
        }
        Ok(Some(reader))
    };
    match (open(files.0)?, open(Some(files.1))?) {
        (Some(mut before), Some(mut after)) => same_markdown_evidence(&mut before, &mut after),
        // A missing payload can only be an attested, strictly later redaction.
        _ => Ok(true),
    }
}
