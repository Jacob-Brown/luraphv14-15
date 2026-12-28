//! Luraph v15.2 only. This binary is the v15.2 implementation profile
//! (`profile.rs`, compiled only into this crate) on the shared
//! `luraph-core` engine. Files of any other version are rejected by
//! that profile before capture; this binary contains no code path
//! that could lift them. The v15.2-only anti-format preprocessing
//! (`unformat.rs`) likewise lives in this crate, not in the engine.

mod profile;
mod unformat;

use std::process::ExitCode;

fn main() -> ExitCode {
    luraph_core::entry::<profile::V152>()
}
