//! `PS-PROJ-00..08` canonical CBOR `KernelTraceEvent` for `TraceSpec` differential verification
//! against the compiled Lean 4 `wvn-spec-oracle` (`Op 216` & `Op 279`).

use wvn_core::bounds::{BoundedSqlInt, PositiveSqlInt};
use wvn_core::cbor::{CborValue, decode as cbor_decode, encode as cbor_encode};
use wvn_core::crypto::Digest;
use wvn_core::error::{CoreError, Result};
use wvn_core::ids::SegmentId;

/// Canonical Ring 0 state-machine names (`PS-PROJ-01..08`).
pub mod machines {
    pub const LOG_APPENDER: &str = "LogAppenderMachine";
    pub const FAILOVER_CHECKPOINT: &str = "FailoverCheckpointMachine";
    pub const IDENTITY_TOKEN: &str = "IdentityTokenMachine";
    pub const PACK_REDACTION: &str = "PackRedactionMachine";
    pub const CHECK_SETTLEMENT: &str = "CheckSettlementMachine";
    pub const PARALLEL_MERGE_TRAIN: &str = "ParallelMergeTrainMachine";
    pub const RELEASE_BISECT: &str = "ReleaseBisectMachine";
    pub const BUNDLE_VERIFY: &str = "BundleVerifyMachine";
}

/// `[0, action_name]` | `[1, stutter_reason]` (`PS-PROJ-00`).
#[derive(Debug, Clone, PartialEq, Eq)]
pub enum TraceKind {
    Action(SegmentId),
    Stutter(SegmentId),
}

impl TraceKind {
    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        match self {
            Self::Action(name) => CborValue::Array(vec![
                CborValue::Uint(0),
                CborValue::Text(name.as_str().to_owned()),
            ]),
            Self::Stutter(reason) => CborValue::Array(vec![
                CborValue::Uint(1),
                CborValue::Text(reason.as_str().to_owned()),
            ]),
        }
    }

    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 2 {
            return Err(CoreError::InvalidCbor(
                "TraceKind expects 2-element array".into(),
            ));
        }
        let seg = SegmentId::parse(arr[1].as_text()?)?;
        match arr[0].as_u64()? {
            0 => Ok(Self::Action(seg)),
            1 => Ok(Self::Stutter(seg)),
            tag => Err(CoreError::InvalidCbor(format!(
                "unknown TraceKind tag {tag}"
            ))),
        }
    }
}

/// `KernelTraceEvent = [1, ordinal, writer_epoch, machine, trace_kind, pre_state_digest, post_state_digest, abstract_projection]`.
#[derive(Debug, Clone, PartialEq, Eq)]
pub struct KernelTraceEvent {
    pub ordinal: BoundedSqlInt,
    pub writer_epoch: PositiveSqlInt,
    pub machine: SegmentId,
    pub trace_kind: TraceKind,
    pub pre_state_digest: Digest,
    pub post_state_digest: Digest,
    pub abstract_projection: CborValue,
}

impl KernelTraceEvent {
    #[must_use]
    pub fn to_cbor(&self) -> CborValue {
        CborValue::Array(vec![
            CborValue::Uint(1),
            CborValue::Uint(self.ordinal.get()),
            CborValue::Uint(self.writer_epoch.get()),
            CborValue::Text(self.machine.as_str().to_owned()),
            self.trace_kind.to_cbor(),
            self.pre_state_digest.to_cbor(),
            self.post_state_digest.to_cbor(),
            self.abstract_projection.clone(),
        ])
    }

    pub fn from_cbor(v: &CborValue) -> Result<Self> {
        let arr = v.as_array()?;
        if arr.len() != 8 {
            return Err(CoreError::InvalidCbor(format!(
                "KernelTraceEvent expects 8 elements, got {}",
                arr.len()
            )));
        }
        if arr[0].as_u64()? != 1 {
            return Err(CoreError::InvalidCbor(
                "unsupported KernelTraceEvent version".into(),
            ));
        }
        Ok(Self {
            ordinal: BoundedSqlInt::new(arr[1].as_u64()?)?,
            writer_epoch: PositiveSqlInt::new(arr[2].as_u64()?)?,
            machine: SegmentId::parse(arr[3].as_text()?)?,
            trace_kind: TraceKind::from_cbor(&arr[4])?,
            pre_state_digest: Digest::from_cbor(&arr[5])?,
            post_state_digest: Digest::from_cbor(&arr[6])?,
            abstract_projection: arr[7].clone(),
        })
    }

    pub fn encode_canonical(&self) -> Result<Vec<u8>> {
        cbor_encode(&self.to_cbor())
    }

    pub fn decode_canonical(raw: &[u8]) -> Result<Self> {
        let val = cbor_decode(raw)?;
        Self::from_cbor(&val)
    }
}

/// Bounded projections for differential replay. These record the journal
/// cut and the catalog epoch, not the live lease or physical store.
#[cfg(feature = "trace")]
mod replay {
    use super::*;
    use crate::{JournalReplayState, MemberStore};
    use wvn_core::{
        CborValue::{Array, Map, Null, Text, Uint},
        HashAlg, PqcVerifier, digest_bytes,
    };

    // Model identities in formal/traces/corpus.json. The simulation checks
    // these against the pinned record before consuming the stream.
    struct Model {
        name: &'static str,
        cfg: &'static str,
        tla: &'static str,
    }

    const LOG: Model = Model {
        name: machines::LOG_APPENDER,
        cfg: "c9fad8e5f7f27f0351a9aa6107f6a1bc84805be280fcaf6cb1952f780d126385",
        tla: "7f3e08caac96a8d7908a128f8dadccc53374851c89295994e4c5832125828b11",
    };

    const CATALOG: Model = Model {
        name: machines::PACK_REDACTION,
        cfg: "88deda4005464e4d4c041d1dd49715cedb321df3a054f84733977525ec11e17d",
        tla: "07f4cdfdb38934c1dddbe69b3aec4e36dca06af0dcb9c964424f0980e210a437",
    };

    fn journal(state: &JournalReplayState) -> CborValue {
        Array(vec![
            Uint(state.journal_len()),
            Uint(state.cur_epoch),
            state
                .epoch_owner
                .get(&state.cur_epoch)
                .map_or(Null, |s| Text(s.clone())),
            state.clock.map_or(Null, |c| Uint(c.prev_clock_ms.get())),
            state.tip_frame_digest().map_or(Null, Digest::to_cbor),
        ])
    }

    fn catalog(state: &JournalReplayState) -> CborValue {
        Array(vec![
            Uint(state.storage_epoch.get()),
            Uint(state.seen_pack_ulids.len() as u64),
            Uint(state.retired_refs.len() as u64),
            Uint(state.redacted_log.len() as u64),
        ])
    }

    fn event(
        ordinal: BoundedSqlInt,
        writer_epoch: PositiveSqlInt,
        model: Model,
        action: &str,
        before: CborValue,
        after: CborValue,
    ) -> Vec<u8> {
        // Only fixed-size tuples, validated header fields and static labels
        // reach this point. No fallible state transition follows acceptance.
        let commit = |v| digest_bytes(HashAlg::Sha384, &cbor_encode(v).expect("bounded trace cut"));
        let label = |s: &str| SegmentId::parse(s).expect("static trace label");
        let trace_kind = if before == after {
            TraceKind::Stutter(label("Unchanged"))
        } else {
            TraceKind::Action(label(action))
        };
        KernelTraceEvent {
            ordinal,
            writer_epoch,
            machine: label(model.name),
            trace_kind,
            pre_state_digest: commit(&before),
            post_state_digest: commit(&after),
            abstract_projection: Map(vec![
                (Text("args".into()), Array(vec![])),
                (Text("after".into()), after),
                (Text("before".into()), before),
                (Text("cfg_sha256".into()), Text(model.cfg.into())),
                (Text("tla_sha256".into()), Text(model.tla.into())),
            ]),
        }
        .encode_canonical()
        .expect("bounded trace event")
    }

    impl JournalReplayState {
        /// Emit two canonical PS-PROJ-00 events per accepted full-store
        /// frame, in journal then catalog order. Rejected frames emit none.
        /// As in `apply_on_disk_frame_with_store`, supply a member store for
        /// the content-aware pass. Each sink call carries one complete CBOR item.
        pub fn apply_on_disk_frame_traced(
            &mut self,
            raw: &[u8],
            verifier: &dyn PqcVerifier,
            members: Option<&dyn MemberStore>,
            mut emit: impl FnMut(&[u8]),
        ) -> Result<Digest> {
            let ordinal = BoundedSqlInt::new(self.journal_len())?;
            let old_epoch = self.cur_epoch;
            let old_log = journal(self);
            let old_catalog = catalog(self);
            let digest = self.apply_on_disk_frame_with_store(raw, verifier, members)?;
            let epoch = PositiveSqlInt::new(self.cur_epoch).expect("validated writer epoch");
            let action = if ordinal.get() == 0 {
                "Genesis"
            } else if old_epoch != self.cur_epoch {
                "Claim"
            } else {
                "Offer"
            };
            emit(&event(ordinal, epoch, LOG, action, old_log, journal(self)));
            emit(&event(
                ordinal,
                epoch,
                CATALOG,
                "CatalogEpoch",
                old_catalog,
                catalog(self),
            ));
            Ok(digest)
        }
    }
}
