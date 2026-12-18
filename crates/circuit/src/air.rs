//! The statement AIR: one AIR per circuit, its preprocessed trace and
//! periodic columns from the layout alone, its constraints and its bus
//! interactions (layout module documentation for the columns and the
//! buses).
//!
//! # Constraints, per row
//!
//! - Gate: `q_m·w0·w1 + Σ_k q_k·w_k + q_c = 0` (degree 3).
//! - Hash part (circuits with hash calls), with `a`, `h`, `bit` the absorbed,
//!   digest and bit cells, primes the next row's:
//!   - the `HashAir` constraints on its columns (`HashAir::eval_rows`, with
//!     the round constants and selectors, `Hold` and the output-row
//!     selector periodic; degree 3, RPO 4);
//!   - `Jive · bit · (1 − bit) = 0` (degree 3, `HashAir`'s Jive selector):
//!     a Merkle bit is boolean;
//!   - `Hold · (bit' − bit) = 0` (degree 2): the bit is held across its
//!     permutation, like the absorbed cells (`HashAir`'s `Hold`). Link
//!     reads the bit on a level's row 0 and its input port on another row
//!     (the bit's slot, layout module): the hold makes them one value;
//!   - for `e < D`, `link · (1 − bit') · (a'_e − h_e) = 0` and
//!     `link · bit' · (a'_{D+e} − h_e) = 0` (degree 3): on the digest row of
//!     a call followed by a Merkle level, the level's accumulator half
//!     (`l` for bit 0, `r` for bit 1) is this digest. The other half is the
//!     sibling, a free witness. With `bit ∉ {0, 1}` both halves could be the
//!     digest: the boolean constraint excludes it.
//!
//! # Interactions, per row (Plonky3 global interactions inside the one AIR)
//!
//! In this order (Plonky3 packs same-bus interactions greedily, in order,
//! into fraction columns of degree at most `2^q + 1 − zk`, `2^q` the quotient
//! bucket before the zero-knowledge doubling: 4 in zero knowledge on every
//! suite; without it 3 on the Poseidon2 suites and 5 on the RPO ones):
//!
//! 1. bus `"wire"`: each row-0 tuple `(id, pv_i)` or `(id, c)` with count
//!    `first · n`. Its fields are constants and public values, of symbolic
//!    degree 0, so the tuple adds nothing to a column's denominator degree.
//! 2. bus `"wire"`: `(id_k, w_k)` with count `cnt_k`, `k = 0..4`.
//! 3. bus `"wire"` (hash part): each input port `(pin_id_p, Σ_l
//!    pin_sel_{p,l} · a_l + pin_sel_{p,W} · bit)` with count `pin_cnt_p` (one
//!    port, two on gl-rpo, four on kb-rpo: layout module), then each output port
//!    `(pout_id_q, Σ_e pout_sel_{q,e} · h_e)` with count `pout_cnt_q` (one,
//!    two on kb-rpo). The selectors
//!    are periodic, the ids and counts preprocessed. Their values have
//!    degree 2: in zero knowledge each sits alone in its fraction column, but
//!    for the first input port's, which shares one with a gate tuple
//!    (`1 + 1 + 2`). On kb-rpo
//!    (more than three ports: `layout::degree_one_ports`) each port reads a
//!    main column `v` of its own instead, `sel_l·(v − cell_l) = 0` for every
//!    cell it may read and `(1 − Σ_l sel_l)·v = 0` (degree 2): the tuples
//!    have degree 1, three per fraction column in zero knowledge.
//! 4. bus `"byte"`: `(w0)` with count `q_rng`; `(table)` with count `−mult`,
//!    `table` the last periodic column.
//!
//! Every count is a preprocessed column or `first` times a constant, never a
//! row selector (Plonky3 reads `is_first_row` differently in the prover's
//! permutation trace and in the STARK). The declared per-row bound of each
//! count is its maximum over the rows (from the layout), `1` for `q_rng`, and
//! `0` for the table side (Plonky3's `Count::provided`).
//!
//! Next-row reads: the hash part's constraints read the next row of the
//! `HashAir` state, absorbed and digest columns (`HashAir::next_row_columns`)
//! and of `bit`; `main_next_row_columns` lists exactly these (none without a
//! hash part). No constraint reads the next preprocessed row (nor could a
//! periodic one be read there). Every next-row selector (`Absorb`, `Hold`,
//! `DigestWindow`, `link`, and the periodic round, concluding and idle
//! selectors) is `0` on the trace's last row: the height is a multiple of
//! the rows per permutation, so the last row is a permutation's output row,
//! of the last call or of a padding permutation, and no Merkle level
//! follows the last call.

use std::borrow::Cow;
use std::marker::PhantomData;
use std::sync::Arc;

use p3_air::symbolic::AirLayout;
use p3_air::{Air, AirBuilder, BaseAir, WindowAccess};
use p3_batch_stark::symbolic::{
    get_log_num_quotient_chunks, get_max_constraint_degree, get_symbolic_constraints,
};
use p3_field::{PrimeCharacteristicRing, PrimeField64};
use p3_lookup::{
    Count, InteractionBuilder, InteractionSymbolicBuilder, LogUpGadget, LookupProtocol, Lookups,
};
use p3_matrix::dense::RowMajorMatrix;
use p3_uni_stark::AirConstraints;
use pq_air::{AirSuite, HashAir, PermutationAir};

use crate::layout::{BYTE_BUS, HashCols, MAIN, PREP, Row0Tuple, Row0Value, WIRE_BUS};

/// The hash part of a statement AIR: its columns and the declared per-row
/// bounds of its port counts.
#[derive(Clone, Debug)]
pub(crate) struct HashPart {
    pub(crate) cols: HashCols,
    /// The count bound of each input port.
    pub(crate) pin_weight: Vec<u32>,
    /// The count bound of each output port.
    pub(crate) pout_weight: Vec<u32>,
}

/// The AIR of one circuit of suite `S`. Built by
/// [`CircuitBuilder::build`](crate::CircuitBuilder::build); everything in it
/// — height, preprocessed trace, row-0 tuples, count bounds — comes from the
/// circuit alone, never from a witness.
pub struct StatementAir<S: AirSuite> {
    height: usize,
    n_public: usize,
    row0: Vec<Row0Tuple<S::F>>,
    weights: [u32; 4],
    hash: Option<HashPart>,
    prep: Arc<RowMajorMatrix<S::F>>,
    /// The periodic columns: the hash part's (`HashCols::periodic_columns`),
    /// then the byte table.
    periodic: Arc<Vec<Vec<S::F>>>,
    _suite: PhantomData<S>,
}

impl<S: AirSuite> Clone for StatementAir<S> {
    fn clone(&self) -> Self {
        Self {
            height: self.height,
            n_public: self.n_public,
            row0: self.row0.clone(),
            weights: self.weights,
            hash: self.hash.clone(),
            prep: Arc::clone(&self.prep),
            periodic: Arc::clone(&self.periodic),
            _suite: PhantomData,
        }
    }
}

impl<S: AirSuite> StatementAir<S> {
    pub(crate) fn new(
        height: usize,
        n_public: usize,
        row0: Vec<Row0Tuple<S::F>>,
        weights: [u32; 4],
        hash: Option<HashPart>,
        prep: Arc<RowMajorMatrix<S::F>>,
        periodic: Arc<Vec<Vec<S::F>>>,
    ) -> Self {
        Self {
            height,
            n_public,
            row0,
            weights,
            hash,
            prep,
            periodic,
            _suite: PhantomData,
        }
    }

    /// The trace height.
    pub fn height(&self) -> usize {
        self.height
    }

    /// The hash part's columns, if the circuit has hash calls.
    pub(crate) fn hash_cols(&self) -> Option<&HashCols> {
        self.hash.as_ref().map(|h| &h.cols)
    }

    /// The row-0 tuples of the wire bus.
    pub(crate) fn row0_tuples(&self) -> usize {
        self.row0.len()
    }

    /// The sum of the declared per-row count bounds: Plonky3's LogUp weight
    /// (`Σ weight · height < p` must hold).
    pub(crate) fn total_count_weight(&self) -> u64 {
        let row0: u64 = self.row0.iter().map(|t| u64::from(t.n)).sum();
        let cells: u64 = self.weights.iter().map(|&w| u64::from(w)).sum();
        let ports = self.hash.as_ref().map_or(0, |h| {
            h.pin_weight
                .iter()
                .chain(&h.pout_weight)
                .map(|&w| u64::from(w))
                .sum::<u64>()
        });
        // The byte query: `q_rng ≤ 1`; the table side declares 0.
        row0 + cells + ports + 1
    }

    /// The lookups as Plonky3 packs them for a non-ZK configuration: the
    /// same-bus interactions folded into fraction columns within the
    /// quotient's degree budget (`p3_batch_stark::common`).
    pub(crate) fn packed_lookups(&self) -> Lookups<S::F> {
        let gadget = LogUpGadget::new();
        let unpacked = Lookups::<S::F>::from_air::<S::F, Self>(self)
            .unwrap_or_else(|e| panic!("{}: lookups: {e}", S::NAME));
        let log_chunks = get_log_num_quotient_chunks::<S::F, S::F, Self, _>(
            self,
            AirLayout::from_air(self),
            self.height,
            &unpacked,
            0,
            &gadget,
        );
        let budget = (1usize << log_chunks) + 1;
        unpacked.pack_same_bus_with_degree(budget, |lookup| {
            gadget.constraint_degree_with_transition(lookup, 0)
        })
    }

    /// Plonky3's check that every next-row column a constraint reads (the
    /// packed LogUp columns included) is declared in
    /// `main_next_row_columns` / `preprocessed_next_row_columns`, as its
    /// prover and verifier run it: an undeclared read is `Err` naming the
    /// column.
    pub(crate) fn check_next_row_reads(&self) -> Result<(), String> {
        let packed = self.packed_lookups();
        let gadget = LogUpGadget::new();
        let layout = AirLayout::from_air(self);
        let num_lookups = packed.len();
        let layout = AirLayout {
            permutation_width: if num_lookups == 0 { 0 } else { num_lookups + 1 },
            num_permutation_challenges: num_lookups * gadget.num_challenges(),
            num_permutation_values: usize::from(num_lookups > 0),
            ..layout
        };
        let mut builder = InteractionSymbolicBuilder::<S::F, S::F>::new(layout);
        gadget.eval_air_and_lookups(self, &mut builder, &packed);
        AirConstraints::new(self, builder.finish())
            .check_next_row_reads()
            .map_err(|e| format!("{e:?}"))
    }

    /// The serialization of the circuit digest (spec §2.6 O6 item 4), every
    /// integer as one element:
    ///
    /// 1. the shape `[log2 h, w_main, w_prep, n_pub, n_per, n_pin, n_pout]`;
    /// 2. each periodic column, in column order: its length, then its values;
    /// 3. the row-0 tuples of the wire bus: their number, then each as
    ///    `[id, 0, i, n]` (public value `i`) or `[id, 1, c, n]` (constant
    ///    `c`), `n` its count;
    /// 4. the count bounds: the four gate cells', then (with a hash part)
    ///    each input port's, then each output port's;
    /// 5. the suite's constraint constants outside the periodic columns
    ///    (`PermutationAir::constraint_constants`): on kb-rpo `c_fin`, then
    ///    round 0's forward and inverse constants; nothing on the other
    ///    suites;
    /// 6. the hash part's sponge block lengths (`HashAir::blocks`, the
    ///    mask's selectors): their number, then each (`0` without a hash
    ///    part).
    ///
    /// The preprocessed columns are not in it (their commitment is the
    /// verifier key's).
    pub(crate) fn digest_input(&self) -> Vec<S::F> {
        let int = |x: usize| -> S::F {
            assert!((x as u64) < S::F::ORDER_U64, "circuit digest: {x} ≥ p");
            S::F::from_usize(x)
        };
        let periodic = BaseAir::<S::F>::periodic_columns(self);
        let pins = self.hash.as_ref().map_or(0, |h| h.cols.pins.len());
        let pouts = self.hash.as_ref().map_or(0, |h| h.cols.pouts.len());
        let mut out: Vec<S::F> = [
            self.height.trailing_zeros() as usize,
            BaseAir::<S::F>::width(self),
            BaseAir::<S::F>::preprocessed_width(self),
            self.n_public,
            periodic.len(),
            pins,
            pouts,
        ]
        .map(int)
        .to_vec();
        for column in periodic.iter() {
            out.push(int(column.len()));
            out.extend_from_slice(column);
        }
        out.push(int(self.row0.len()));
        for t in &self.row0 {
            let (kind, value) = match t.value {
                Row0Value::Public(i) => (0, int(i)),
                Row0Value::Constant(c) => (1, c),
            };
            out.extend([int(t.id as usize), int(kind), value, int(t.n as usize)]);
        }
        out.extend(self.weights.map(|w| int(w as usize)));
        if let Some(hash) = &self.hash {
            out.extend(hash.pin_weight.iter().map(|&w| int(w as usize)));
            out.extend(hash.pout_weight.iter().map(|&w| int(w as usize)));
        }
        out.extend(PermutationAir::<S>::constraint_constants());
        let blocks = self.hash.as_ref().map_or(&[][..], |h| &h.cols.blocks[..]);
        out.push(int(blocks.len()));
        out.extend(blocks.iter().map(|&b| int(b)));
        out
    }

    /// The lookups as Plonky3's batch STARK packs them for a configuration
    /// with (`is_zk = 1`) or without (`0`) zero knowledge, with the log2 of
    /// the quotient bucket before the ZK doubling: the budget
    /// `2^log_chunks + 1 − is_zk` of `ProverData::from_airs_and_degrees`
    /// (`p3_batch_stark::common`), no override.
    pub(crate) fn packed_lookups_for(&self, is_zk: usize) -> (Lookups<S::F>, usize) {
        let gadget = LogUpGadget::new();
        let unpacked = Lookups::<S::F>::from_air::<S::F, Self>(self)
            .unwrap_or_else(|e| panic!("{}: lookups: {e}", S::NAME));
        let log_chunks = get_log_num_quotient_chunks::<S::F, S::F, Self, _>(
            self,
            AirLayout::from_air(self),
            self.height,
            &unpacked,
            is_zk,
            &gadget,
        );
        let budget = (1usize << log_chunks) + 1 - is_zk;
        let packed = unpacked.pack_same_bus_with_degree(budget, |lookup| {
            gadget.constraint_degree_with_transition(lookup, 0)
        });
        (packed, log_chunks)
    }

    /// The constraints Plonky3's batch STARK folds with the powers of one
    /// challenge (base and extension, the packed LogUp constraints
    /// included) and their largest degree, for the packing of
    /// [`Self::packed_lookups_for`].
    pub(crate) fn constraint_shape(&self, is_zk: usize) -> crate::ConstraintShape {
        let gadget = LogUpGadget::new();
        let (packed, log_chunks) = self.packed_lookups_for(is_zk);
        let (base, ext) = get_symbolic_constraints::<S::F, S::F, Self, _>(
            self,
            AirLayout::from_air(self),
            &packed,
            &gadget,
        );
        let max_degree = get_max_constraint_degree::<S::F, S::F, Self, _>(
            self,
            AirLayout::from_air(self),
            self.height,
            &packed,
            &gadget,
        );
        crate::ConstraintShape {
            constraints: base.len() + ext.len(),
            max_degree,
            quotient_chunks: 1 << (log_chunks + is_zk),
            main_next: !BaseAir::<S::F>::main_next_row_columns(self).is_empty(),
            preprocessed_next: !BaseAir::<S::F>::preprocessed_next_row_columns(self).is_empty(),
            lookups: packed.len(),
            interactions: packed.iter().map(|l| l.elements.len()).sum(),
            max_message_width: packed
                .iter()
                .flat_map(|l| l.elements.iter().map(Vec::len))
                .max()
                .unwrap_or(0),
        }
    }

    /// The largest constraint degree, the packed LogUp columns included
    /// (non-ZK configuration).
    pub(crate) fn max_constraint_degree(&self) -> usize {
        let packed = self.packed_lookups();
        get_max_constraint_degree::<S::F, S::F, Self, _>(
            self,
            AirLayout::from_air(self),
            self.height,
            &packed,
            &LogUpGadget::new(),
        )
    }
}

impl<S: AirSuite> BaseAir<S::F> for StatementAir<S> {
    fn width(&self) -> usize {
        self.hash.as_ref().map_or(MAIN.width, |h| h.cols.main_width)
    }

    fn preprocessed_trace(&self) -> Option<RowMajorMatrix<S::F>> {
        Some((*self.prep).clone())
    }

    fn preprocessed_width(&self) -> usize {
        self.hash.as_ref().map_or(PREP.width, |h| h.cols.prep_width)
    }

    /// The hash part's next-row reads: the `HashAir` state, absorbed and
    /// digest columns and `bit` (module documentation).
    fn main_next_row_columns(&self) -> Vec<usize> {
        match &self.hash {
            None => Vec::new(),
            Some(h) => HashAir::<S>::next_row_columns()
                .into_iter()
                .map(|c| h.cols.main.start + c)
                .chain([h.cols.bit])
                .collect(),
        }
    }

    fn preprocessed_next_row_columns(&self) -> Vec<usize> {
        Vec::new()
    }

    fn num_public_values(&self) -> usize {
        self.n_public
    }

    /// The hash part's (layout module): none without hash calls.
    fn num_periodic_columns(&self) -> usize {
        self.periodic.len()
    }

    fn periodic_columns(&self) -> Cow<'_, [Vec<S::F>]> {
        Cow::Borrowed(&self.periodic[..])
    }
}

impl<S: AirSuite, AB: InteractionBuilder<F = S::F>> Air<AB> for StatementAir<S> {
    fn eval(&self, builder: &mut AB) {
        let main = builder.main();
        let local = main.current_slice();
        let prep = builder.preprocessed().clone();
        let p = prep.current_slice();
        let w = |k: usize| -> AB::Expr { local[MAIN.w.start + k].into() };
        let q = |k: usize| -> AB::Expr { p[PREP.q.start + k].into() };

        // Gate.
        let product: AB::Expr = p[PREP.q_m].into() * w(0) * w(1);
        let linear = (0..4).fold(AB::Expr::ZERO, |acc, k| acc + q(k) * w(k));
        builder.assert_zero(product + linear + p[PREP.q_c].into());

        // Wire bus: the row-0 tuples first (degree-0 fields).
        let first: AB::Expr = p[PREP.first].into();
        for t in &self.row0 {
            let value: AB::Expr = match t.value {
                Row0Value::Public(i) => builder.public_values()[i].into(),
                Row0Value::Constant(c) => c.into(),
            };
            let id = AB::Expr::from(S::F::from_u32(t.id));
            let count = first.clone() * AB::Expr::from(S::F::from_u32(t.n));
            builder.push_interaction(WIRE_BUS, [id, value], Count::bounded(count, t.n));
        }
        // Wire bus: the gate cells.
        for k in 0..4 {
            let id: AB::Expr = p[PREP.id.start + k].into();
            let count: AB::Expr = p[PREP.cnt.start + k].into();
            builder.push_interaction(WIRE_BUS, [id, w(k)], Count::bounded(count, self.weights[k]));
        }
        if let Some(hash) = &self.hash {
            self.eval_hash(builder, hash);
        }
        // Byte bus.
        builder.push_interaction(BYTE_BUS, [w(0)], Count::bounded(p[PREP.q_rng].into(), 1));
        let mult: AB::Expr = local[MAIN.mult].into();
        // The table: the last periodic column (`0..256`, period 256).
        let table: AB::Expr = builder.periodic_values()[self.periodic.len() - 1].into();
        builder.push_interaction(BYTE_BUS, [table], Count::provided(-mult));
    }
}

impl<S: AirSuite> StatementAir<S> {
    /// The hash part's constraints and ports (module documentation).
    fn eval_hash<AB: InteractionBuilder<F = S::F>>(&self, builder: &mut AB, hash: &HashPart) {
        let d = S::DIGEST_LEN;
        let cols = &hash.cols;
        let main = builder.main();
        let (local, next) = (main.current_slice(), main.next_slice());
        let prep = builder.preprocessed().clone();
        let p = prep.current_slice();
        let (hl, hn) = (&local[cols.main.clone()], &next[cols.main.clone()]);
        let hp = &p[cols.prep.clone()];
        let periodic = builder.periodic_values().to_vec();
        HashAir::<S>::eval_rows(
            builder,
            hl,
            hn,
            hp,
            &periodic[cols.periodic.clone()],
            &cols.blocks,
        );
        let per = |c: usize| -> AB::Expr { periodic[c].into() };

        let a_cols = HashAir::<S>::absorbed_columns();
        let (a, a_next) = (&hl[a_cols.clone()], &hn[a_cols]);
        let h = &hl[HashAir::<S>::digest_columns()];
        let (bit, bit_next): (AB::Expr, AB::Expr) = (local[cols.bit].into(), next[cols.bit].into());
        let pre = |c: usize| -> AB::Expr { p[c].into() };
        let hold = per(cols.periodic.start + HashAir::<S>::hold_column());

        // The bit: boolean on Jive rows, held across the permutation.
        builder.assert_zero(pre(cols.jive) * bit.clone() * (AB::Expr::ONE - bit.clone()));
        builder.when(hold).assert_eq(bit_next.clone(), bit.clone());

        // Link: the next level's accumulator half is this digest.
        let link = pre(cols.link);
        for e in 0..d {
            let left = link.clone() * (AB::Expr::ONE - bit_next.clone());
            builder.assert_zero(left * (a_next[e].into() - h[e].into()));
            let right = link.clone() * bit_next.clone();
            builder.assert_zero(right * (a_next[d + e].into() - h[e].into()));
        }

        // The ports, each a tuple `(id, value)`: input port `p` reads lane l
        // of a or the bit, output port `q` a digest element, by periodic
        // selectors. Where the ports have value columns, `v` holds the
        // selected cell (degree 2) and the tuple reads `v` (degree 1).
        let cells: Vec<AB::Expr> = a
            .iter()
            .chain([&local[cols.bit]])
            .map(|&c| c.into())
            .collect();
        let digest: Vec<AB::Expr> = h.iter().map(|&c| c.into()).collect();
        let ports = cols
            .pins
            .iter()
            .zip(&hash.pin_weight)
            .map(|(port, &weight)| (port, weight, &cells))
            .chain(
                cols.pouts
                    .iter()
                    .zip(&hash.pout_weight)
                    .map(|(port, &weight)| (port, weight, &digest)),
            );
        let mut values = cols.port_values.clone();
        for (port, weight, read) in ports {
            let sels: Vec<AB::Expr> = port.sel.clone().map(per).collect();
            let value = match values.next() {
                None => read
                    .iter()
                    .zip(&sels)
                    .fold(AB::Expr::ZERO, |acc, (cell, sel)| {
                        acc + sel.clone() * cell.clone()
                    }),
                Some(v) => {
                    let v: AB::Expr = local[v].into();
                    for (cell, sel) in read.iter().zip(&sels) {
                        builder.when(sel.clone()).assert_eq(v.clone(), cell.clone());
                    }
                    let none = AB::Expr::ONE - sels.iter().cloned().sum::<AB::Expr>();
                    builder.when(none).assert_zero(v.clone());
                    v
                }
            };
            builder.push_interaction(
                WIRE_BUS,
                [pre(port.id), value],
                Count::bounded(pre(port.cnt), weight),
            );
        }
    }
}

#[cfg(test)]
mod tests {
    use std::sync::Arc;

    use p3_air::BaseAir;
    use p3_field::{PrimeCharacteristicRing, PrimeField64};
    use pq_air::AirSuite;
    use pq_primitives::{Dst, GlP2, GlRpo, GlRpoP2, KbP2, KbRpo, KbRpoP2};

    use crate::layout::Row0Value;
    use crate::{Circuit, CircuitBuilder, Wire};

    /// A circuit with a hash call, publics and a constant on the bus:
    /// `hash(KDF, sk) = d` with `d` public, and `sk_0 + 9` computed twice and
    /// asserted equal.
    fn circuit<S: AirSuite>() -> Circuit<S> {
        let mut b = CircuitBuilder::<S>::new();
        let digest = b.public(S::DIGEST_LEN);
        let sk: Vec<Wire> = (0..S::SECRET_LEN).map(|_| b.witness()).collect();
        let nine = b.constant(S::F::from_u64(9));
        let sum = b.add(sk[0], nine);
        let again = b.add(sk[0], nine);
        b.assert_eq(sum, again);
        let h = b.hash(Dst::Kdf, &sk);
        for (&p, &x) in digest.iter().zip(&h.digest) {
            b.assert_eq(p, x);
        }
        b.build()
    }

    /// The serialization is the spec's sections, read back from the AIR.
    fn sections<S: AirSuite>() {
        let c = circuit::<S>();
        let air = c.air();
        let ser = air.digest_input();
        let u = |x: S::F| x.as_canonical_u64() as usize;
        let periodic = BaseAir::<S::F>::periodic_columns(air);
        let hash = air.hash.as_ref().expect("a hash part");
        let shape: Vec<usize> = ser[..7].iter().map(|&x| u(x)).collect();
        assert_eq!(
            shape,
            [
                air.height().trailing_zeros() as usize,
                BaseAir::<S::F>::width(air),
                BaseAir::<S::F>::preprocessed_width(air),
                BaseAir::<S::F>::num_public_values(air),
                BaseAir::<S::F>::num_periodic_columns(air),
                hash.cols.pins.len(),
                hash.cols.pouts.len(),
            ]
        );
        assert!(!periodic.is_empty());
        let mut at = 7;
        for column in periodic.iter() {
            assert_eq!(u(ser[at]), column.len());
            assert_eq!(&ser[at + 1..at + 1 + column.len()], &column[..]);
            at += 1 + column.len();
        }
        assert_eq!(u(ser[at]), air.row0.len());
        at += 1;
        assert!(
            air.row0
                .iter()
                .any(|t| matches!(t.value, Row0Value::Public(_)))
        );
        assert!(
            air.row0
                .iter()
                .any(|t| matches!(t.value, Row0Value::Constant(_)))
        );
        for t in &air.row0 {
            let (kind, value) = match t.value {
                Row0Value::Public(i) => (0, S::F::from_usize(i)),
                Row0Value::Constant(c) => (1, c),
            };
            assert_eq!(u(ser[at]), t.id as usize);
            assert_eq!(u(ser[at + 1]), kind);
            assert_eq!(ser[at + 2], value);
            assert_eq!(u(ser[at + 3]), t.n as usize);
            at += 4;
        }
        let weights: Vec<usize> = ser[at..at + 4].iter().map(|&x| u(x)).collect();
        assert_eq!(weights, air.weights.map(|w| w as usize));
        at += 4;
        for &w in &hash.pin_weight {
            assert_eq!(u(ser[at]), w as usize);
            at += 1;
        }
        for &w in &hash.pout_weight {
            assert_eq!(u(ser[at]), w as usize);
            at += 1;
        }
        let mut constants = Vec::new();
        if S::STATEMENT_NAME == "kb-rpo" {
            // c_fin, then round 0's forward and inverse constants.
            constants.extend_from_slice(S::concluding_constants().expect("c_fin"));
            constants.extend_from_slice(S::round_constants(0));
            constants.extend_from_slice(S::round_constants(1));
            assert_eq!(constants.len(), 3 * S::WIDTH);
        } else {
            assert!(S::concluding_constants().is_none());
        }
        assert_eq!(&ser[at..at + constants.len()], &constants[..]);
        at += constants.len();
        let blocks: Vec<usize> = ser[at + 1..].iter().map(|&x| u(x)).collect();
        assert_eq!(u(ser[at]), hash.cols.blocks.len());
        assert_eq!(blocks, hash.cols.blocks);
    }

    /// Any change of the shape, a periodic value, a bus tuple or a count
    /// bound changes the serialization.
    fn sensitive<S: AirSuite>() {
        let air = circuit::<S>().air().clone();
        let base = air.digest_input();
        let mut changed = Vec::new();
        let mut a = air.clone();
        a.height *= 2;
        changed.push(("height", a));
        let mut a = air.clone();
        a.n_public += 1;
        changed.push(("public count", a));
        let mut a = air.clone();
        let mut periodic = (*a.periodic).clone();
        periodic[0][1] += S::F::ONE;
        a.periodic = Arc::new(periodic);
        changed.push(("round constant", a));
        let mut a = air.clone();
        let mut periodic = (*a.periodic).clone();
        let port = a.hash.as_ref().expect("a hash part").cols.pouts[0]
            .sel
            .start;
        let n = periodic[port].len();
        periodic[port][S::DIGEST_LEN % n] += S::F::ONE;
        a.periodic = Arc::new(periodic);
        changed.push(("port selector", a));
        let mut a = air.clone();
        let mut periodic = (*a.periodic).clone();
        let last = periodic.len() - 1;
        periodic[last][3] += S::F::ONE;
        a.periodic = Arc::new(periodic);
        changed.push(("byte table", a));
        let mut a = air.clone();
        a.hash.as_mut().expect("a hash part").cols.blocks[0] += 1;
        changed.push(("block length", a));
        let mut a = air.clone();
        let t = a
            .row0
            .iter_mut()
            .find(|t| matches!(t.value, Row0Value::Constant(_)))
            .expect("a constant");
        t.value = Row0Value::Constant(S::F::from_u64(10));
        changed.push(("bus constant", a));
        let mut a = air.clone();
        a.row0[0].n += 1;
        changed.push(("bus count", a));
        let mut a = air.clone();
        a.weights[3] += 1;
        changed.push(("gate weight", a));
        let mut a = air.clone();
        a.hash.as_mut().expect("a hash part").pout_weight[0] += 1;
        changed.push(("output-port weight", a));
        for (what, a) in changed {
            assert_ne!(a.digest_input(), base, "{}: {what}", S::NAME);
        }
    }

    #[test]
    fn digest_input_sections() {
        sections::<GlP2>();
        sections::<GlRpo>();
        sections::<KbP2>();
        sections::<KbRpo>();
        sections::<GlRpoP2>();
        sections::<KbRpoP2>();
    }

    #[test]
    fn digest_input_sensitive() {
        sensitive::<GlP2>();
        sensitive::<GlRpo>();
        sensitive::<KbP2>();
        sensitive::<KbRpo>();
        sensitive::<GlRpoP2>();
        sensitive::<KbRpoP2>();
    }

    /// A mixed suite's AIR is its statement suite's: the same serialization
    /// (the circuit digest differs only by the proof hash that absorbs it).
    #[test]
    fn mixed_suite_air_is_its_statement_suites() {
        assert_eq!(
            circuit::<GlRpoP2>().air().digest_input(),
            circuit::<GlRpo>().air().digest_input()
        );
        assert_eq!(
            circuit::<KbRpoP2>().air().digest_input(),
            circuit::<KbRpo>().air().digest_input()
        );
    }
}
