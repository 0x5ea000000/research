//! Writes the test vectors of every suite (spec §9) with seed [`SEED`]:
//! `<dir>/<suite>/{pol,transfer,poq}.json`. The mixed suites (`gl-rpo-p2`,
//! `kb-rpo-p2`) read their statement suite's (`gl-rpo`, `kb-rpo`).
//!
//! Usage: `cargo run -p pq-statements --bin gen_vectors -- <dir>`.

use std::env;
use std::io;
use std::path::PathBuf;
use std::process::ExitCode;

use pq_primitives::{GlP2, GlRpo, KbP2, KbRpo, Suite};
use pq_statements::vectors::{SEED, write_vectors};

fn main() -> io::Result<ExitCode> {
    let mut args = env::args_os().skip(1);
    let (Some(dir), None) = (args.next().map(PathBuf::from), args.next()) else {
        eprintln!("usage: gen_vectors <dir>");
        return Ok(ExitCode::from(2));
    };
    write_vectors::<GlP2>(&dir.join(GlP2::NAME), SEED)?;
    write_vectors::<GlRpo>(&dir.join(GlRpo::NAME), SEED)?;
    write_vectors::<KbP2>(&dir.join(KbP2::NAME), SEED)?;
    write_vectors::<KbRpo>(&dir.join(KbRpo::NAME), SEED)?;
    Ok(ExitCode::SUCCESS)
}
