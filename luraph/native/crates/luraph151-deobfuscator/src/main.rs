//! Luraph v15.1 only. This binary is the v15.1 implementation profile
//! (`profile.rs`, compiled only into this crate) on the shared
//! `luraph-core` engine. Files of any other version are rejected by
//! that profile before capture; this binary contains no code path
//! that could lift them.

mod profile;

use std::process::ExitCode;

fn main() -> ExitCode {
    luraph_core::entry::<profile::V151>()
}
