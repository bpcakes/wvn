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
