//! The benchmark matrices of prover A, of prover A2, of prover B with
//! FRI, with STIR and with WHIR, and of prover C, in zero knowledge.
//!
//! Every row is a statement, a suite with its challenge extension, a
//! soundness regime and a FRI shape. The calculator (`pq-security`) sizes it
//! to 128 classical bits ([`rows::evaluate`]: the fewest queries and the
//! least grinding of `pq_security::tune`, then `pq_security::assess` for the
//! three regimes and the zero-knowledge terms), and gives its expected bytes
//! (`pq_security::size`). A row the calculator cannot bring to 128 bits, or
//! whose zero-knowledge check (D4) fails, is infeasible: listed with the
//! reason, never proven. The others are proven in zero knowledge, verified
//! with a key rebuilt from the circuit and measured ([`measure()`]) with each
//! bulk generator of prover A (`pq_prover::BulkRng`), on one thread and on
//! the pool, each measurement in a child process of its own for its peak
//! memory.
//!
//! - [`spec`]: the axes and the row identifiers (prover A's, prover A2's
//!   prefixed `a2|`, and prover B's prefixed `b-fri|`, `b-stir|` or
//!   `b-whir|`; prover C's `c|`).
//! - [`rows`]: the row sets (the main matrix, PoQ, the baseline, the grinding
//!   trade-off, the FRI shape sweep), built without proving anything.
//! - [`mod@measure`]: one row's proofs, verifications and byte breakdown.
//! - [`rows_a2`], [`measure_a2`], [`report_a2`]: prover A2's row sets (sized
//!   by `pq_security::prover_a2`), its measurement and its document's tables,
//!   next to each other prover's over the cells both CSVs hold.
//! - [`rows_b`], [`measure_b`], [`report_b`]: prover B's row sets (sized by
//!   `pq_security::prover_b`, `pq_security::prover_b_stir` and
//!   `pq_security::prover_b_whir`), its measurement and its FRI document's
//!   tables.
//! - [`rows_stir`], [`report_stir`]: STIR's own sweeps and calibration rows,
//!   and its document's tables, next to A's and B-FRI's.
//! - [`rows_whir`], [`report_whir`]: WHIR's own sweeps and calibration rows,
//!   and its document's tables, next to A's, B-FRI's and B-STIR's.
//! - [`rows_c`], [`measure_c`], [`report_c`]: prover C's row sets (sized by
//!   `pq_security::prover_c`, not reviewed yet: provisional), its
//!   measurement (the verification split into the reading of the constraint
//!   system and the rest) and its tables next to the other candidates'; no
//!   row of C below 128.00 bits is proven, written as feasible or printed.
//! - [`report_mixed`]: the tables of a CSV of the mixed suites or of KB⁶: the
//!   comparators restricted to its suites and extensions, each mixed suite
//!   next to its two parents, and each suite over KB⁶ next to itself over KB⁵
//!   and KB⁸, on the same prover.
//! - [`table`]: the resumable CSV.
//! - [`repin`]: a CSV re-pinned on the current calculator (`--repin`).
//! - [`report`]: the document's Markdown tables, from the CSV.
//! - [`fast_report`]: the 2026-12-10 document's tables (the wallet budget,
//!   the re-pin on calculator v2).
//! - [`progress`]: the progress log of a long run.
//! - [`cpus`]: CPU lists and the children's pinning (`matrix`, `profile_b`).
//! - [`trace_map`]: the trace maps (binary `trace_map`): where each
//!   statement circuit's trace goes, by component, with its proof bytes.
//!
//! Only the suites' own proof hash (Poseidon2 or RPO, spec §1.5) appears; the
//! extensions are GL³, GL⁵, KB⁵ and KB⁸ (never GL², KB⁴: security review
//! §4.7), and, for provers B and C alone and on request (`--suites kb6`), KB⁶
//! (spec §12.2, §14.2).

pub mod cpus;
pub mod fast_report;
pub mod measure;
pub mod measure_a2;
pub mod measure_b;
pub mod measure_c;
pub mod progress;
pub mod repin;
pub mod report;
pub mod report_a2;
pub mod report_b;
pub mod report_c;
pub mod report_mixed;
pub mod report_stir;
pub mod report_whir;
pub mod rows;
pub mod rows_a2;
pub mod rows_b;
pub mod rows_c;
pub mod rows_stir;
pub mod rows_whir;
pub mod spec;
pub mod table;
pub mod trace_map;

pub use measure::{Breakdown, Measured, ProofStats, measure};
pub use rows::{Figures, Instances, Row, Status, evaluate};
pub use spec::{Section, Spec, Statement, SuiteExt};

/// A row of any prover's matrix, as the runner, the CSV and the progress
/// log read it.
pub trait MatrixRow: Clone {
    /// What was asked.
    fn spec(&self) -> &Spec;
    /// The verdict.
    fn status(&self) -> &Status;
    /// The same row with another status (a failed proof: unbuildable).
    fn with_status(&self, status: Status) -> Self;
    /// Its CSV record, measured by a one-thread child (`one`) and a pool
    /// child (`pool`), if any.
    fn record(&self, one: Option<&Measured>, pool: Option<&Measured>) -> table::Record;
    /// Its parameters, compactly (the measurement-sharing key).
    fn params_string(&self) -> String;
    /// The expected bytes, `+∞` without a model.
    fn model_bytes(&self) -> f64;
}

impl MatrixRow for Row {
    fn spec(&self) -> &Spec {
        &self.spec
    }

    fn status(&self) -> &Status {
        &self.status
    }

    fn with_status(&self, status: Status) -> Self {
        Self {
            status,
            ..self.clone()
        }
    }

    fn record(&self, one: Option<&Measured>, pool: Option<&Measured>) -> table::Record {
        table::record(self, one, pool)
    }

    fn params_string(&self) -> String {
        table::params_string(self)
    }

    fn model_bytes(&self) -> f64 {
        Row::model_bytes(self)
    }
}
