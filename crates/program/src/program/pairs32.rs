use rustc_hash::FxHashMap;
use std::fmt;
use std::sync::{Mutex, OnceLock};

use vlk_types::types::CType;

#[derive(Clone)]
pub struct Declaration {
    pub params: Vec<CType>,
    pub ret: Option<CType>,
}

impl fmt::Debug for Declaration {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        // Preserve the tuple formatting exposed by Image's debug output.
        fmt::Debug::fmt(&(&self.params, &self.ret), f)
    }
}

#[derive(Debug, Default)]
pub struct CallEvidence {
    pub pairs: u64,
    pub high_result: bool,
    pub sources: [Vec<u64>; 16],
}

#[derive(Debug, Default)]
pub struct Cache {
    /// By function start, size and depth of inference.
    pub types: Mutex<FxHashMap<(u64, u64, u8), Option<Declaration>>>,
    pub callers: OnceLock<FxHashMap<u64, CallEvidence>>,
}
