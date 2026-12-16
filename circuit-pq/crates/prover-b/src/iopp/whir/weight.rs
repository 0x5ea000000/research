//! WHIR's weight (spec §12.9, *The weight*; ePrint 2024/1586, Construction
//! 5.1, item 2(e)i): `ŵ_i = Z·W_i(X)`, `W_i` a sum of terms `c·eq(pow(z,
//! m_i), X)` whose first variables earlier folds have fixed.
//!
//! - [`pow_point`]: `pow(z, m) = (z, z², z⁴, …, z^{2^{m−1}})` (Definition
//!   4.2), so that a polynomial of `2^m` coefficients at `z` is its
//!   multilinear view at `pow(z, m)`;
//! - [`eq_eval`]: `eq(a, x) = Π_l (a_l·x_l + (1 − a_l)(1 − x_l))`;
//! - [`eq_table`]: `c·eq(a, b)` on the hypercube `b ∈ {0, 1}^m`;
//! - [`Weight`]: `W_i` as its terms, with [`Weight::add`] (a new term),
//!   [`Weight::fold`] (the first variable fixed, Claim 4.15's order),
//!   [`Weight::eval`] and [`Weight::table`] (on the hypercube).
//!
//! On the hypercube, index `b` has bit `l − 1` for `X_l`, as a coefficient
//! index has bit `l − 1` for `x^{2^{l−1}}` (§12.9: `f̂`'s coefficient of
//! `Π_{j∈S} X_j` is `f`'s of `x^e`, `e = Σ_{j∈S} 2^{j−1}`).

use p3_field::Field;

/// `pow(z, m) = (z, z², z⁴, …, z^{2^{m−1}})` (Definition 4.2).
pub fn pow_point<EF: Field>(z: EF, m: usize) -> Vec<EF> {
    let mut out = Vec::with_capacity(m);
    let mut x = z;
    for _ in 0..m {
        out.push(x);
        x = x.square();
    }
    out
}

/// `eq(a, x) = Π_l (a_l·x_l + (1 − a_l)(1 − x_l))` over the common length of
/// `a` and `x`.
pub fn eq_eval<EF: Field>(a: &[EF], x: &[EF]) -> EF {
    a.iter()
        .zip(x)
        .map(|(&a, &x)| a * x + (EF::ONE - a) * (EF::ONE - x))
        .product()
}

/// `c·eq(a, b)` for every `b ∈ {0, 1}^m`, `m = a.len()`, index `b` with bit
/// `l − 1` for `X_l`.
pub fn eq_table<EF: Field>(a: &[EF], c: EF) -> Vec<EF> {
    let mut table = Vec::with_capacity(1 << a.len());
    table.push(c);
    // X_m first, so that X_1 ends at bit 0.
    for &al in a.iter().rev() {
        let next: Vec<EF> = table
            .iter()
            .flat_map(|&e| {
                let one = e * al;
                [e - one, one]
            })
            .collect();
        table = next;
    }
    table
}

/// `W_i` (module documentation): its terms `c·eq(a, X)`, each with its free
/// coordinates `a` (the fixed ones are folded into `c`).
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Weight<EF> {
    vars: usize,
    terms: Vec<(EF, Vec<EF>)>,
}

impl<EF: Field> Weight<EF> {
    /// The zero weight of `vars` variables.
    pub fn new(vars: usize) -> Self {
        Self {
            vars,
            terms: Vec::new(),
        }
    }

    /// Its variable count.
    pub fn vars(&self) -> usize {
        self.vars
    }

    /// Its term count.
    pub fn len(&self) -> usize {
        self.terms.len()
    }

    /// Whether it has no term (it is `0`).
    pub fn is_empty(&self) -> bool {
        self.terms.is_empty()
    }

    /// Adds `coeff·eq(pow(point, vars), X)`.
    pub fn add(&mut self, point: EF, coeff: EF) {
        self.terms.push((coeff, pow_point(point, self.vars)));
    }

    /// Fixes the first variable to `alpha`: every term's first coordinate
    /// `a_1` leaves its factor `eq(a_1, α)` in the coefficient. A weight of
    /// no variable is unchanged.
    pub fn fold(&mut self, alpha: EF) {
        if self.vars == 0 {
            return;
        }
        for (c, a) in &mut self.terms {
            *c *= eq_eval(&a[..1], &[alpha]);
            a.remove(0);
        }
        self.vars -= 1;
    }

    /// `W(x)` for `x` of [`Self::vars`] coordinates.
    pub fn eval(&self, x: &[EF]) -> EF {
        self.terms.iter().map(|(c, a)| *c * eq_eval(a, x)).sum()
    }

    /// `W` on the hypercube, `2^vars` values, index `b` with bit `l − 1` for
    /// `X_l`.
    pub fn table(&self) -> Vec<EF> {
        let mut out = vec![EF::ZERO; 1 << self.vars];
        let terms: Vec<(Vec<EF>, EF)> = self.terms.iter().map(|(c, a)| (a.clone(), *c)).collect();
        add_eq_tables(&mut out, &terms);
        out
    }
}

/// The low variables of [`add_eq_tables`]' split: `eq(a, ·)` is the product
/// of a table of the first `LOW_VARS` coordinates and one of the rest.
const LOW_VARS: usize = 10;

/// `table += Σ_j c_j·eq(a_j, ·)` on the hypercube for the terms `(a_j, c_j)`
/// (`table.len() = 2^{a_j.len()}` for every `j`), in parallel with the
/// `parallel` feature: with `b = (b_lo, b_hi)` split after the first
/// [`LOW_VARS`] variables, `c·eq(a, b) = eq(a_lo, b_lo)·(c·eq(a_hi, b_hi))`,
/// so each block of `2^LOW_VARS` entries of one `b_hi` adds every term's
/// low table scaled by one value. The products are exact, so the table is
/// [`add_eq_table`]'s, term after term, to the bit.
pub(crate) fn add_eq_tables<EF: Field>(table: &mut [EF], terms: &[(Vec<EF>, EF)]) {
    let Some((a0, _)) = terms.first() else {
        return;
    };
    let vars = a0.len();
    debug_assert_eq!(table.len(), 1 << vars);
    let lo = vars.min(LOW_VARS);
    // Per term: eq(a_lo, ·) on 2^lo entries, c·eq(a_hi, ·) on 2^{vars−lo}.
    let split: Vec<(Vec<EF>, Vec<EF>)> = terms
        .iter()
        .map(|(a, c)| {
            debug_assert_eq!(a.len(), vars);
            (eq_table(&a[..lo], EF::ONE), eq_table(&a[lo..], *c))
        })
        .collect();
    let block = |(h, out): (usize, &mut [EF])| {
        for (low, high) in &split {
            let scale = high[h];
            for (o, &l) in out.iter_mut().zip(low) {
                *o += l * scale;
            }
        }
    };
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        table.par_chunks_mut(1 << lo).enumerate().for_each(block);
    }
    #[cfg(not(feature = "parallel"))]
    table.chunks_mut(1 << lo).enumerate().for_each(block);
}

/// `table += c·eq(a, ·)` on the hypercube (`table.len() = 2^{a.len()}`), in
/// parallel with the `parallel` feature.
#[cfg(test)]
pub(crate) fn add_eq_table<EF: Field>(table: &mut [EF], a: &[EF], c: EF) {
    let eq = eq_table(a, c);
    #[cfg(feature = "parallel")]
    {
        use rayon::prelude::*;
        table
            .par_iter_mut()
            .zip(eq.par_iter())
            .for_each(|(t, &e)| *t += e);
    }
    #[cfg(not(feature = "parallel"))]
    table.iter_mut().zip(&eq).for_each(|(t, &e)| *t += e);
}

#[cfg(test)]
mod tests {
    use p3_field::PrimeCharacteristicRing;
    use p3_field::extension::BinomialExtensionField;
    use p3_goldilocks::Goldilocks;

    use super::*;

    type E = BinomialExtensionField<Goldilocks, 2>;

    /// The split sum equals the terms added one by one, to the bit, at
    /// variable counts below, at and above the split.
    #[test]
    fn add_eq_tables_is_add_eq_table_term_by_term() {
        let e = |x: u64| E::from_u64(x.wrapping_mul(0x9e37_79b9_7f4a_7c15) >> 7);
        for vars in [0, 1, 3, LOW_VARS, LOW_VARS + 3] {
            let terms: Vec<(Vec<E>, E)> = (0..5)
                .map(|j| {
                    (
                        (0..vars).map(|l| e(100 * j + l as u64 + 1)).collect(),
                        e(j + 7),
                    )
                })
                .collect();
            let start: Vec<E> = (0..1u64 << vars).map(|i| e(i + 1000)).collect();
            let mut one_by_one = start.clone();
            for (a, c) in &terms {
                add_eq_table(&mut one_by_one, a, *c);
            }
            let mut split = start;
            add_eq_tables(&mut split, &terms);
            assert_eq!(split, one_by_one, "{vars} variables");
        }
    }
}
