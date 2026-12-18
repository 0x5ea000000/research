//! Writes the test vectors of every suite (spec §9) with seed [`SEED`]:
//! `<dir>/<suite>/{pol,transfer,poq}.json`, and the supplementary ones,
//! `{transfer_inactive,pol_rejected,transfer_rejected,poq_rejected}.json`.
//! The mixed suites (`gl-rpo-p2`,
//! `kb-rpo-p2`) read their statement suite's (`gl-rpo`, `kb-rpo`).
//!
//! Usage: `cargo run -p pq-statements --bin gen_vectors -- <dir>`.

use std::env;
use std::io;
use std::path::{Path, PathBuf};
use std::process::ExitCode;

use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_statements::vectors::{SEED, write_supplement, write_vectors};

fn write<S: Suite>(dir: &Path) -> io::Result<()> {
    let dir = dir.join(S::NAME);
    write_vectors::<S>(&dir, SEED)?;
    write_supplement::<S>(&dir, SEED)
}

fn main() -> io::Result<ExitCode> {
    let mut args = env::args_os().skip(1);
    let (Some(dir), None) = (args.next().map(PathBuf::from), args.next()) else {
        eprintln!("usage: gen_vectors <dir>");
        return Ok(ExitCode::from(2));
    };
    write::<GlP2>(&dir)?;
    write::<GlRpo>(&dir)?;
    write::<KbP2>(&dir)?;
    write::<KbRpo>(&dir)?;
    Ok(ExitCode::SUCCESS)
}
