//! Prover D's matrix: PoL, ZKTransfer and PoQ (one row per role) at every
//! named set, one CSV row each on the standard output.
//!
//! ```text
//! taskset -c 0,2,4,6 cargo run --release -p pq-bench --bin matrix_d -- [pol|transfer|poq …]
//! ```
//!
//! D is outside the matrix of the other provers (`matrix`): its statements are
//! over other hashes, and its named sets leave no suite, extension or blowup
//! to sweep. Every proof is made in a rayon pool of four threads and of one,
//! and verified. Times are medians of `BENCH_RUNS` (default 3) runs, and the
//! proof size is the mean over the same runs, whose entropy is fixed. The
//! proving time starts from the assignment: the generation of the witness, on
//! four threads, is a column of its own. The peak memory includes the
//! constraint system, which the configuration holds.

use std::sync::Arc;
use std::time::Instant;

use pq_prover_d::DConfig;
use pq_prover_d::circuit::blocks::Blocked;
use pq_prover_d::circuit::native::{
    QuotaRole, build_pol, build_poq, build_transfer, check_pol, check_poq, check_transfer,
};
use pq_prover_d::circuit::{pol::Pol, poq::Poq, transfer::Transfer};
use pq_prover_d::config::{NamedSet, named_sets};
use pq_prover_d::security::assess;
use pq_prover_d::size;
use rand::SeedableRng;
use rand::rngs::StdRng;
use rayon::{ThreadPool, ThreadPoolBuilder};

/// One instance: its role, and a closure giving the public values, the witness
/// and the byte inputs.
type Case = (
    &'static str,
    Box<dyn Fn() -> (Vec<bool>, Vec<bool>, Vec<u8>) + Sync>,
);

/// The configuration of `statement` at `set`, and its cases.
fn cases(statement: &str, blocked: &Arc<Blocked>, set: &NamedSet) -> (DConfig, Vec<Case>) {
    let blocked = blocked.clone();
    let params = set.params.clone();
    let rng = || StdRng::seed_from_u64(0);
    match statement {
        "pol" => {
            let (_, _, p, w) = build_pol(&mut rng());
            let out = check_pol(&p, &w).expect("honest");
            let pol = Pol::from_blocked(blocked, params).expect("accepted");
            let config = pol.config.clone();
            let f = move || {
                (
                    Pol::publics(&p, &out),
                    pol.assign(&p, &out, &w),
                    p.msg.to_vec(),
                )
            };
            (config, vec![("-", Box::new(f))])
        }
        "transfer" => {
            let (_, p, w) = build_transfer(&mut rng(), 4, 8);
            let out = check_transfer(&p, &w).expect("honest");
            let transfer = Transfer::from_blocked(blocked, params).expect("accepted");
            let config = transfer.config.clone();
            let f = move || {
                (
                    Transfer::publics(&p, &out),
                    transfer.assign(&p, &out, &w),
                    p.msg.to_vec(),
                )
            };
            (config, vec![("-", Box::new(f))])
        }
        "poq" => {
            let poq = Arc::new(Poq::from_blocked(blocked, params).expect("accepted"));
            let config = poq.config.clone();
            let cases = QuotaRole::ALL
                .map(|role| {
                    let (p, w) = build_poq(&mut rng(), role);
                    let out = check_poq(&p, &w).expect("honest");
                    let label = match role {
                        QuotaRole::Core => "core",
                        QuotaRole::Leader => "leader",
                        QuotaRole::Pow => "pow",
                    };
                    let poq = poq.clone();
                    let f = move || {
                        (
                            Poq::publics(&p, &out),
                            poq.assign(&p, &out, &w),
                            Poq::msg(&p).to_vec(),
                        )
                    };
                    (label, Box::new(f) as Box<dyn Fn() -> _ + Sync>)
                })
                .into_iter()
                .collect();
            (config, cases)
        }
        _ => panic!("unknown statement {statement}"),
    }
}

fn blocked(statement: &str) -> Arc<Blocked> {
    Arc::new(match statement {
        "pol" => Pol::blocked(),
        "transfer" => Transfer::blocked(),
        "poq" => Poq::blocked(),
        _ => panic!("unknown statement {statement}"),
    })
}

fn median(mut xs: Vec<f64>) -> f64 {
    xs.sort_by(f64::total_cmp);
    xs[xs.len() / 2]
}

fn ms<T>(f: impl FnOnce() -> T) -> (T, f64) {
    let t = Instant::now();
    let out = f();
    (out, t.elapsed().as_secs_f64() * 1e3)
}

/// `VmHWM` or `VmRSS` of this process, in MB.
fn status_mb(field: &str) -> f64 {
    let s = std::fs::read_to_string("/proc/self/status").unwrap_or_default();
    s.lines()
        .find(|l| l.starts_with(field))
        .and_then(|l| l.split_whitespace().nth(1)?.parse::<f64>().ok())
        .map_or(f64::NAN, |kb| kb / 1024.0)
}

/// Resets `VmHWM` to the current RSS (Linux ≥ 4.0).
fn reset_peak() {
    let _ = std::fs::write("/proc/self/clear_refs", "5");
}

fn pool(n: usize) -> ThreadPool {
    ThreadPoolBuilder::new()
        .num_threads(n)
        .build()
        .expect("pool")
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let mut statements: Vec<&str> = args.iter().map(String::as_str).collect();
    if statements.is_empty() {
        statements = vec!["pol", "transfer", "poq"];
    }
    let runs: usize = std::env::var("BENCH_RUNS")
        .ok()
        .and_then(|s| s.parse().ok())
        .unwrap_or(3);
    let (p1, p4) = (pool(1), pool(4));
    println!(
        "statement,role,set,regime,stages,nominal_blowup,real_rate_used_over_m,log_half,\
         witness_bits,proof_bytes_mean,proof_bytes_min,proof_bytes_max,predicted_bytes,\
         witness_ms,prove_ms_1t,prove_ms_4t,verify_ms,rss_before_prove_mb,peak_rss_prove_mb,\
         algebraic_bits,composed_bits,binding_term,runs"
    );
    for statement in statements {
        let blocked = blocked(statement);
        for set in named_sets()
            .into_iter()
            .filter(|s| s.name.starts_with(&format!("{statement}/")))
        {
            let (config, cases) = cases(statement, &blocked, &set);
            let (params, dims) = (config.params(), config.dims());
            let report = assess(&dims.shape, params, set.regime).expect("assessed");
            let weakest = report
                .terms
                .iter()
                .find(|t| t.bits == report.algebraic_bits)
                .expect("the least term");
            let binding = format!(
                "{} (stage {}; pow {})",
                weakest.label,
                weakest.stage.map_or("-".into(), |s| s.to_string()),
                weakest.pow
            );
            let stages = params
                .stages
                .iter()
                .map(|s| {
                    format!(
                        "({} {} {} {})",
                        s.log_fold, s.log_inv_rate, s.queries, s.pow
                    )
                })
                .collect::<Vec<_>>()
                .join(" ");
            let blowup = params
                .stages
                .iter()
                .map(|s| (1usize << s.log_inv_rate).to_string())
                .collect::<Vec<_>>()
                .join(" ");
            let rate = dims
                .stages
                .iter()
                .map(|d| format!("{:.4}", d.used as f64 / (1u64 << d.log_domain) as f64))
                .collect::<Vec<_>>()
                .join(" ");
            let predicted = size::expected(dims.nvar(), &dims.stages, params.salt_elems).total;
            for (role, case) in &cases {
                let mut wit = Vec::new();
                let mut input = None;
                for _ in 0..runs {
                    let (x, t) = p4.install(|| ms(case));
                    wit.push(t);
                    input = Some(x);
                }
                let (publics, witness, bytes) = input.expect("a run");
                let prove = |pool: &ThreadPool, s: u8| {
                    pool.install(|| {
                        ms(|| {
                            config
                                .prove_with_entropy(&publics, &witness, &bytes, || Ok([s; 32]))
                                .expect("proof")
                                .bytes
                        })
                    })
                };
                let rss_before = status_mb("VmRSS");
                reset_peak();
                let mut proofs = Vec::new();
                let mut t4 = Vec::new();
                for s in 0..runs {
                    let (proof, t) = prove(&p4, s as u8);
                    t4.push(t);
                    proofs.push(proof);
                }
                let peak = status_mb("VmHWM");
                let t1: Vec<f64> = (0..runs).map(|s| prove(&p1, s as u8).1).collect();
                let tv: Vec<f64> = proofs
                    .iter()
                    .map(|p| ms(|| config.verify(&publics, &bytes, p).expect("verifies")).1)
                    .collect();
                let lens: Vec<usize> = proofs.iter().map(Vec::len).collect();
                let mean = lens.iter().sum::<usize>() as f64 / lens.len() as f64;
                println!(
                    "{statement},{role},{},{},{stages},{blowup},{rate},{},{},{mean:.0},{},{},{predicted:.0},{:.1},{:.1},{:.1},{:.2},{rss_before:.0},{peak:.0},{:.3},{:.2},{binding},{runs}",
                    set.name,
                    set.regime.label(),
                    dims.shape.log_half,
                    blocked.num_witness,
                    lens.iter().min().unwrap(),
                    lens.iter().max().unwrap(),
                    median(wit),
                    median(t1),
                    median(t4),
                    median(tv),
                    report.algebraic_bits,
                    report.composed_bits,
                );
            }
        }
    }
}
