//! A progress log for following a long run live (`tail -f`): one line per
//! finished row, a header per phase, flushed line by line.
//!
//! ```text
//! <UTC time> [<phase>] <done>/<total> (<pct>%) <statement> <suite> <ext> <regime> b=<blowup> q=<queries> → <bytes> B, prove1 <ms> ms, pool <ms> ms [<fast generator>; ctr <1 thr>/<pool>, chacha <1 thr>/<pool>] | elapsed <h:mm> ETA <h:mm> run ETA <h:mm>
//! ```
//!
//! Prover B's phases are named by the candidate ([`phase_label`]: `[b-fri
//! main]`, `[b-stir main]`, `[b-whir main]`); STIR's and WHIR's shape
//! sweeps also show the first fold, the later folds, the final length, the
//! cap and the batching.
//!
//! A pool-only pass ([`Progress::pool_label`], the wallet pass: `4t`) logs
//! its pool times under that label, with its budget verdict:
//!
//! ```text
//! … → <bytes> B, 4t <ms> ms [<fast generator>; ctr <ms>, chacha <ms>] <within|over> budget <ms> ms | …
//! ```
//!
//! The ETA is the mean time of the rows measured so far in the phase times
//! the rows left; rows resumed from the CSV, copied or skipped count as done
//! but not in the mean. When the runner announces the rows left to do
//! ([`Progress::pending`], [`Progress::run_pending`]), the rows left are
//! those, so the resumed rows of a re-pinned CSV do not inflate it. The run ETA is the same over the whole run, its
//! rows announced first ([`Progress::run_total`]); rows it counts as left
//! that end up copied or skipped make it an overestimate.

use std::fs::{File, OpenOptions};
use std::io::Write;
use std::path::Path;
use std::time::{Instant, SystemTime, UNIX_EPOCH};

use crate::table::Record;

/// How a row was finished.
#[derive(Clone, Copy, Debug, PartialEq)]
pub enum Done {
    /// Proven and measured now, in this many seconds.
    Measured(f64),
    /// Its configuration was measured under another key; copied.
    Copied,
    /// Already in the CSV: skipped.
    Resumed,
    /// Not proven (infeasible), or its proving failed (unbuildable): the
    /// record carries the reason.
    Skipped,
}

/// The progress log.
pub struct Progress {
    file: Option<File>,
    phase: String,
    total: usize,
    done: usize,
    measured: usize,
    measured_secs: f64,
    start: Instant,
    /// The whole run: rows announced, done, measured, and the measured rows'
    /// seconds.
    run_total: usize,
    run_done: usize,
    run_measured: usize,
    run_measured_secs: f64,
    /// The label of the pool times of a pool-only pass (`4t`), which then
    /// logs no one-thread times and each row's wallet budget verdict.
    pub pool_label: Option<String>,
    /// The rows left to do when the phase started, if known
    /// ([`Progress::pending`]), and the phase's rows done since that were
    /// not resumed.
    pending: Option<usize>,
    fresh: usize,
    /// The same over the whole run ([`Progress::run_pending`]).
    run_pending: Option<usize>,
    run_fresh: usize,
}

/// `YYYY-MM-DD HH:MM:SS` UTC of `secs` since the Unix epoch.
pub fn utc(secs: u64) -> String {
    let days = (secs / 86_400) as i64;
    let rem = secs % 86_400;
    // Civil date from days (H. Hinnant's algorithm).
    let z = days + 719_468;
    let era = z.div_euclid(146_097);
    let doe = z - era * 146_097;
    let yoe = (doe - doe / 1460 + doe / 36_524 - doe / 146_096) / 365;
    let doy = doe - (365 * yoe + yoe / 4 - yoe / 100);
    let mp = (5 * doy + 2) / 153;
    let d = doy - (153 * mp + 2) / 5 + 1;
    let m = if mp < 10 { mp + 3 } else { mp - 9 };
    let y = yoe + era * 400 + i64::from(m <= 2);
    format!(
        "{y:04}-{m:02}-{d:02} {:02}:{:02}:{:02}Z",
        rem / 3600,
        rem / 60 % 60,
        rem % 60
    )
}

/// `h:mm` of `secs`.
pub fn hmm(secs: f64) -> String {
    let m = (secs.max(0.0) / 60.0).round() as u64;
    format!("{}:{:02}", m / 60, m % 60)
}

fn now() -> String {
    utc(SystemTime::now()
        .duration_since(UNIX_EPOCH)
        .map_or(0, |d| d.as_secs()))
}

impl Progress {
    /// A log appending to `path` (its directory created); `None` writes
    /// nothing.
    pub fn open(path: Option<&Path>) -> Self {
        let file = path.and_then(|p| {
            if let Some(dir) = p.parent() {
                std::fs::create_dir_all(dir).ok()?;
            }
            OpenOptions::new().create(true).append(true).open(p).ok()
        });
        Self {
            file,
            phase: String::new(),
            total: 0,
            done: 0,
            measured: 0,
            measured_secs: 0.0,
            start: Instant::now(),
            run_total: 0,
            run_done: 0,
            run_measured: 0,
            run_measured_secs: 0.0,
            pool_label: None,
            pending: None,
            fresh: 0,
            run_pending: None,
            run_fresh: 0,
        }
    }

    /// Announces how many of the phase's rows are left to do (the others
    /// are resumed from the CSV): the ETA then counts only those, not the
    /// resumed rows still to be passed over (a re-pinned CSV is mostly
    /// resumed).
    pub fn pending(&mut self, rows: usize) {
        self.pending = Some(rows);
    }

    /// [`Self::pending`] for the whole run.
    pub fn run_pending(&mut self, rows: usize) {
        self.run_pending = Some(rows);
    }

    /// The rows the ETA counts as left: the announced pending rows not yet
    /// done, else every row not yet passed.
    fn left(total: usize, done: usize, pending: Option<usize>, fresh: usize) -> f64 {
        pending.map_or(total.saturating_sub(done), |p| p.saturating_sub(fresh)) as f64
    }

    /// Announces the whole run's `total` rows (every phase), for the run
    /// ETA; logged as a line.
    pub fn run_total(&mut self, total: usize) {
        self.run_total = total;
        let line = format!("{} [run] start: {total} rows", now());
        self.write(&line);
    }

    /// The ETA of the whole run, `?` before any row was measured or without
    /// an announced total.
    pub fn run_eta(&self) -> String {
        if self.run_measured == 0 || self.run_total == 0 {
            return "?".into();
        }
        let left = Self::left(
            self.run_total,
            self.run_done,
            self.run_pending,
            self.run_fresh,
        );
        hmm(self.run_measured_secs / self.run_measured as f64 * left)
    }

    fn write(&mut self, line: &str) {
        if let Some(f) = &mut self.file {
            let _ = writeln!(f, "{line}");
            let _ = f.flush();
        }
    }

    /// Starts phase `name` of `total` rows: its header line.
    pub fn phase(&mut self, name: &str, total: usize) {
        self.phase = name.to_string();
        self.total = total;
        self.done = 0;
        self.measured = 0;
        self.measured_secs = 0.0;
        self.pending = None;
        self.fresh = 0;
        self.start = Instant::now();
        let line = format!("{} [{name}] start: {total} rows", now());
        self.write(&line);
    }

    /// The ETA of the phase, `?` before any row was measured.
    pub fn eta(&self) -> String {
        if self.measured == 0 {
            return "?".into();
        }
        let left = Self::left(self.total, self.done, self.pending, self.fresh);
        hmm(self.measured_secs / self.measured as f64 * left)
    }

    /// The line of a finished row (without the time stamp).
    pub fn line(&self, rec: &Record, how: Done) -> String {
        let pct = 100.0 * self.done as f64 / self.total.max(1) as f64;
        let blowup = rec
            .get("log_blowup")
            .parse::<u32>()
            .map_or("?".to_string(), |lb| (1u64 << lb).to_string());
        let mut shape = String::new();
        match rec.get("section").as_str() {
            "grinding" => {
                shape = format!(
                    " qp={} mg={}",
                    rec.get("query_pow_budget"),
                    rec.get("max_grinding")
                );
            }
            "stir-shape" | "stir-extended" | "whir-shape" | "whir-extended" | "model-check"
                if !rec.get("log_first_folding").is_empty() =>
            {
                let pow = |c: &str| {
                    rec.get(c)
                        .parse::<u32>()
                        .map_or("?".to_string(), |x| (1u64 << x).to_string())
                };
                shape = format!(
                    " first={} folding={} final={} cap={} {}",
                    pow("log_first_folding"),
                    pow("log_arity"),
                    pow("log_final"),
                    rec.get("cap"),
                    rec.get("batching")
                );
            }
            "fri-shape" | "fri-extended" => {
                let pow = |c: &str| {
                    rec.get(c)
                        .parse::<u32>()
                        .map_or("?".to_string(), |x| (1u64 << x).to_string())
                };
                shape = format!(
                    " arity={} final={} cap={}",
                    pow("log_arity"),
                    pow("log_final"),
                    rec.get("cap")
                );
                // Prover B's own axes.
                if !rec.get("batching").is_empty() {
                    shape += &format!(
                        " coset-leaves={} {}",
                        rec.get("coset_leaves"),
                        rec.get("batching")
                    );
                }
            }
            _ => {}
        }
        let q = rec.get("queries");
        let what = match (how, rec.get("status").as_str()) {
            (Done::Resumed, _) => format!(
                "resumed (already done: {}{})",
                rec.get("status"),
                if rec.get("bytes_mean").is_empty() {
                    String::new()
                } else {
                    format!(", {} B", rec.get("bytes_mean"))
                }
            ),
            (_, "infeasible" | "unbuildable") => {
                format!("{}: {}", rec.get("status"), rec.get("reason"))
            }
            (how, _) if self.pool_label.is_some() => format!(
                "{} B, {} {} ms{}{}{}",
                rec.get("bytes_mean"),
                self.pool_label.as_deref().unwrap_or_default(),
                or_dash(&rec.get("prove_ms_pool")),
                if rec.get("fast_rng").is_empty() {
                    String::new()
                } else {
                    format!(
                        " [{}; ctr {}, chacha {}]",
                        rec.get("fast_rng"),
                        or_dash(&rec.get("prove_ms_pool_ctr")),
                        or_dash(&rec.get("prove_ms_pool_chacha")),
                    )
                },
                match (
                    crate::table::wallet_budget_ms(&rec.get("statement")),
                    rec.num("prove_ms_pool")
                ) {
                    (Some(budget), Some(ms)) => format!(
                        " {} budget {budget:.0} ms",
                        if ms < budget { "within" } else { "over" }
                    ),
                    _ => String::new(),
                },
                if how == Done::Copied {
                    format!(" (as {})", rec.get("measured_as"))
                } else {
                    String::new()
                }
            ),
            (how, _) => format!(
                "{} B, prove1 {} ms, pool {} ms{}{}",
                rec.get("bytes_mean"),
                or_dash(&rec.get("prove_ms_1t")),
                or_dash(&rec.get("prove_ms_pool")),
                if rec.get("fast_rng").is_empty() {
                    String::new()
                } else {
                    format!(
                        " [{}; ctr {}/{}, chacha {}/{}]",
                        rec.get("fast_rng"),
                        or_dash(&rec.get("prove_ms_1t_ctr")),
                        or_dash(&rec.get("prove_ms_pool_ctr")),
                        or_dash(&rec.get("prove_ms_1t_chacha")),
                        or_dash(&rec.get("prove_ms_pool_chacha")),
                    )
                },
                if how == Done::Copied {
                    format!(" (as {})", rec.get("measured_as"))
                } else {
                    String::new()
                }
            ),
        };
        format!(
            "[{}] {}/{} ({pct:.0}%) {} {} {} {} b={blowup} q={}{shape} → {what} | elapsed {} ETA {}{}",
            self.phase,
            self.done,
            self.total,
            rec.get("statement"),
            rec.get("suite"),
            rec.get("ext"),
            rec.get("regime"),
            if q.is_empty() { "-".into() } else { q },
            hmm(self.start.elapsed().as_secs_f64()),
            self.eta(),
            if self.run_total == 0 {
                String::new()
            } else {
                format!(" run ETA {}", self.run_eta())
            },
        )
    }

    /// Logs a note of the current phase (a child's timeout).
    pub fn note(&mut self, what: &str) {
        let line = format!("{} [{}] {what}", now(), self.phase);
        self.write(&line);
    }

    /// Logs a finished row.
    pub fn row(&mut self, rec: &Record, how: Done) {
        self.done += 1;
        self.run_done += 1;
        if how != Done::Resumed {
            self.fresh += 1;
            self.run_fresh += 1;
        }
        if let Done::Measured(secs) = how {
            self.measured += 1;
            self.measured_secs += secs;
            self.run_measured += 1;
            self.run_measured_secs += secs;
        }
        let line = format!("{} {}", now(), self.line(rec, how));
        self.write(&line);
    }
}

/// The progress log's label of phase `phase` of `prover`'s run: prover A2's
/// phases are tagged `a2`, prover B's by the candidate (`b-fri main`,
/// `b-stir main`), prover C's `c` (`c main`, `c c-extended`); a phase
/// already tagged is kept.
pub fn phase_label(prover: crate::spec::Prover, phase: &str) -> String {
    match prover {
        crate::spec::Prover::A => phase.to_string(),
        crate::spec::Prover::C if !phase.starts_with("c ") => format!("c {phase}"),
        crate::spec::Prover::C => phase.to_string(),
        b if phase.starts_with(b.name()) => phase.to_string(),
        b => format!("{} {phase}", b.name()),
    }
}

fn or_dash(s: &str) -> &str {
    if s.is_empty() { "-" } else { s }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn utc_dates() {
        assert_eq!(utc(0), "1970-01-01 00:00:00Z");
        assert_eq!(utc(951_782_400), "2000-02-29 00:00:00Z");
        assert_eq!(utc(1_796_774_400 + 3_661), "2026-12-09 01:01:01Z");
    }

    #[test]
    fn eta_from_measured_rows() {
        let mut p = Progress::open(None);
        p.phase("main", 4);
        assert_eq!(p.eta(), "?");
        let rec = Record::default();
        p.row(&rec, Done::Resumed);
        assert_eq!(p.eta(), "?");
        p.row(&rec, Done::Measured(600.0));
        // 600 s per measured row, two rows left.
        assert_eq!(p.eta(), "0:20");
        assert!(p.line(&rec, Done::Skipped).starts_with("[main] 2/4 (50%)"));
        assert_eq!(hmm(3600.0 * 2.0 + 59.0 * 60.0), "2:59");
    }

    #[test]
    fn run_eta_across_phases() {
        let mut p = Progress::open(None);
        p.run_total(10);
        p.phase("main", 4);
        assert_eq!(p.run_eta(), "?");
        let rec = Record::default();
        p.row(&rec, Done::Measured(60.0));
        p.row(&rec, Done::Copied);
        p.phase("poq", 6);
        p.row(&rec, Done::Measured(120.0));
        // 90 s per measured row, 7 rows left of 10.
        assert_eq!(p.run_eta(), "0:11");
        assert!(p.line(&rec, Done::Skipped).ends_with("run ETA 0:11"));
    }

    #[test]
    fn eta_counts_the_pending_rows_only() {
        let mut p = Progress::open(None);
        p.run_total(100);
        p.run_pending(3);
        p.phase("main", 100);
        p.pending(3);
        let rec = Record::default();
        for _ in 0..10 {
            p.row(&rec, Done::Resumed);
        }
        p.row(&rec, Done::Measured(600.0));
        // Two pending rows left, not 89.
        assert_eq!(p.eta(), "0:20");
        assert_eq!(p.run_eta(), "0:20");
        p.row(&rec, Done::Copied);
        assert_eq!(p.eta(), "0:10");
        // A new phase forgets the previous phase's pending count.
        p.phase("poq", 4);
        p.row(&rec, Done::Measured(60.0));
        assert_eq!(p.eta(), "0:03");
    }

    #[test]
    fn pool_only_line_shows_the_budget() {
        let mut p = Progress::open(None);
        p.pool_label = Some("4t".into());
        p.phase("wallet-4t", 2);
        let mut rec = Record::default();
        for (c, v) in [
            ("statement", "PoL"),
            ("status", "feasible"),
            ("bytes_mean", "500000"),
            ("prove_ms_pool", "2900"),
            ("fast_rng", "chacha12"),
            ("prove_ms_pool_ctr", "3100"),
            ("prove_ms_pool_chacha", "2900"),
        ] {
            rec.set(c, v);
        }
        p.row(&rec, Done::Measured(30.0));
        let line = p.line(&rec, Done::Measured(30.0));
        assert!(
            line.contains(
                "→ 500000 B, 4t 2900 ms [chacha12; ctr 3100, chacha 2900] within budget 3000 ms |"
            ),
            "{line}"
        );
        rec.set("statement", "ZKTransfer");
        rec.set("prove_ms_pool", "15000");
        assert!(
            p.line(&rec, Done::Measured(30.0))
                .contains("over budget 15000 ms")
        );
    }
}
