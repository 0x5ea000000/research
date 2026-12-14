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
        for (c, a) in &self.terms {
            add_eq_table(&mut out, a, *c);
        }
        out
    }
}

/// `table += c·eq(a, ·)` on the hypercube (`table.len() = 2^{a.len()}`), in
/// parallel with the `parallel` feature.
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
