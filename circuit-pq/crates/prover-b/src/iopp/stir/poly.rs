//! STIR's polynomial algebra (spec §12.8, *Prover* and *Verifier*; ePrint
//! 2024/390, Section 4), over any field: the honest prover's polynomials on
//! coefficients and the verifier's values at a point.
//!
//! - [`poly_fold`]: `PolyFold(f̂, k, r)` (Def 4.7), the polynomial side of
//!   the coset fold `iopp::fold::fold_coset` (Def 4.8);
//! - [`Ans`]: the points `G` and their answers, with the interpolant `Âns`
//!   and the vanishing polynomial `V̂_G` at a point (Defs 4.2 and 4.3);
//! - [`quotient`]: `PolyQuotient(f̂, G)` (Def 4.3), the honest prover's;
//! - [`deg_cor`]: the degree correction (Def 4.12) on coefficients;
//! - [`virtual_value`]: the verifier's value of `DegCor(Quotient(g, G, Ans))`
//!   at a point outside `G`, from `g`'s value there (Defs 4.2 and 4.12);
//! - [`eval_ext`]: a polynomial at a point of its own field (the
//!   out-of-domain replies).
//!
//! Coefficients are ascending: `coeffs[i]` is the coefficient of `X^i`.

use p3_field::{ExtensionField, Field};

/// `p(x)` (Horner), `p` given by its coefficients, `x` in `p`'s field: the
/// replies `β_{i,j} = ĝ_i(r_{i,j}^out)` (spec §12.8, *Prover*). `0` for no
/// coefficients.
pub fn eval_ext<EF: Field>(coeffs: &[EF], x: EF) -> EF {
    coeffs.iter().rev().fold(EF::ZERO, |acc, &c| acc * x + c)
}

/// `PolyFold(f̂, k, r)` (Def 4.7) for `k = 2^log_k`: writing `f̂(X) =
/// Σ_{e<k} X^e·f̂_e(X^k)`, the polynomial `Σ_e r^e·f̂_e`. Its `⌈len/k⌉`
/// coefficients (`len/k` when `k` divides `len`): coefficient `j` is
/// `Σ_e r^e·f̂[j·k + e]`.
///
/// # Panics
///
/// If `2^log_k` does not fit in a `usize`.
pub fn poly_fold<EF: Field>(coeffs: &[EF], log_k: usize, r: EF) -> Vec<EF> {
    let k = u32::try_from(log_k)
        .ok()
        .and_then(|l| 1usize.checked_shl(l))
        .expect("the fold arity fits in a usize");
    coeffs.chunks(k).map(|c| eval_ext(c, r)).collect()
}

/// The points `G` and the answers `Ans : G → EF` of a STIR round (spec
/// §12.8, *Verifier*; Defs 4.2 and 4.3): `Âns` at a point by the
/// barycentric formula, its weights computed once at construction.
#[derive(Clone, Debug, PartialEq, Eq)]
pub struct Ans<EF> {
    /// The points of `G`, pairwise distinct.
    points: Vec<EF>,
    /// `Ans(x_j)`.
    answers: Vec<EF>,
    /// `w_j·Ans(x_j)`, `w_j = 1/Π_{m≠j}(x_j − x_m)` the barycentric weights.
    weighted: Vec<EF>,
}

impl<EF: Field> Ans<EF> {
    /// The answers `answers[j]` at the points `points[j]`. `None` if two
    /// points are equal (`G` is a set, spec §12.8) or the lengths differ.
    pub fn new(points: &[EF], answers: &[EF]) -> Option<Self> {
        if points.len() != answers.len() {
            return None;
        }
        // Π_{m≠j}(x_j − x_m) is zero exactly when x_j is repeated.
        let denominators: Vec<EF> = points
            .iter()
            .enumerate()
            .map(|(j, &xj)| {
                points
                    .iter()
                    .enumerate()
                    .filter(|&(m, _)| m != j)
                    .map(|(_, &xm)| xj - xm)
                    .product()
            })
            .collect();
        let weights = batch_inverse(&denominators)?;
        let weighted = weights.iter().zip(answers).map(|(&w, &a)| w * a).collect();
        Some(Self {
            points: points.to_vec(),
            answers: answers.to_vec(),
            weighted,
        })
    }

    /// `|G|`.
    pub fn len(&self) -> usize {
        self.points.len()
    }

    /// Whether `G` is empty.
    pub fn is_empty(&self) -> bool {
        self.points.is_empty()
    }

    /// The points of `G`, in the order given.
    pub fn points(&self) -> &[EF] {
        &self.points
    }

    /// `Âns(x)`: the polynomial of degree `< |G|` that equals `Ans` on `G`,
    /// at `x` (`0` for an empty `G`).
    pub fn interpolant_at(&self, x: EF) -> EF {
        match self.at(x) {
            Some(at) => at.vanishing * at.sum,
            None => self
                .points
                .iter()
                .zip(&self.answers)
                .find(|&(&p, _)| p == x)
                .map_or(EF::ZERO, |(_, &a)| a),
        }
    }

    /// `V̂_G(x) = Π_{y∈G}(x − y)` (`1` for an empty `G`).
    pub fn vanishing_at(&self, x: EF) -> EF {
        self.points.iter().map(|&y| x - y).product()
    }

    /// `V̂_G`'s `|G| + 1` coefficients (monic), in `O(|G|²)`.
    pub fn vanishing_coeffs(&self) -> Vec<EF> {
        let mut c = Vec::with_capacity(self.points.len() + 1);
        c.push(EF::ONE);
        for &y in &self.points {
            // c ← c·(X − y).
            c.push(EF::ZERO);
            for i in (1..c.len()).rev() {
                c[i] = c[i - 1] - y * c[i];
            }
            c[0] = -y * c[0];
        }
        c
    }

    /// `Âns`'s `|G|` coefficients (none for an empty `G`), in `O(|G|²)`:
    /// `Σ_j w_j·Ans(x_j)·V̂_G(X)/(X − x_j)`.
    pub fn interpolant_coeffs(&self) -> Vec<EF> {
        let g = self.points.len();
        let v = self.vanishing_coeffs();
        let mut out = vec![EF::ZERO; g];
        for (&xj, &wj) in self.points.iter().zip(&self.weighted) {
            // V̂_G / (X − x_j): b_{g−1} = v_g, b_{i−1} = v_i + x_j·b_i.
            let mut b = EF::ZERO;
            for i in (1..=g).rev() {
                b = v[i] + xj * b;
                out[i - 1] += wj * b;
            }
        }
        out
    }

    /// At `x ∉ G`: `V̂_G(x)`, its inverse and `Σ_j w_j·Ans(x_j)/(x − x_j)`
    /// (so that `Âns(x) = V̂_G(x)·sum`), with one inversion. `None` at `x ∈
    /// G`.
    fn at(&self, x: EF) -> Option<At<EF>> {
        let diffs: Vec<EF> = self.points.iter().map(|&y| x - y).collect();
        let vanishing = diffs.iter().copied().product();
        let inverses = batch_inverse(&diffs)?;
        let sum = inverses
            .iter()
            .zip(&self.weighted)
            .map(|(&i, &w)| i * w)
            .sum();
        let vanishing_inv = inverses.iter().copied().product();
        Some(At {
            vanishing,
            vanishing_inv,
            sum,
        })
    }
}

/// [`Ans::at`]'s values at one point.
struct At<EF> {
    vanishing: EF,
    vanishing_inv: EF,
    sum: EF,
}

/// The inverses of `xs` with one field inversion (Montgomery's trick);
/// `None` if any is zero.
fn batch_inverse<EF: Field>(xs: &[EF]) -> Option<Vec<EF>> {
    let mut prefix = Vec::with_capacity(xs.len());
    let mut acc = EF::ONE;
    for &x in xs {
        prefix.push(acc);
        acc *= x;
    }
    let mut inv = acc.try_inverse()?;
    let mut out = vec![EF::ZERO; xs.len()];
    for j in (0..xs.len()).rev() {
        out[j] = inv * prefix[j];
        inv *= xs[j];
    }
    Some(out)
}

/// `PolyQuotient(f̂, G) = (f̂ − Âns)/V̂_G` (Def 4.3), of `len − |G|`
/// coefficients (none if `len ≤ |G|`), for the answers of the honest prover
/// (spec §12.8, *Prover*): `Âns` then equals `f̂` on `G`, so it is `f̂`'s
/// remainder modulo `V̂_G`, and the quotient is `f̂` divided by `V̂_G` (one
/// synthetic division per point of `G`), the remainder dropped. The answers
/// are not read: with answers that differ from `f̂` somewhere on `G`, `f̂ −
/// Âns` is not a multiple of `V̂_G` (Lemma 4.4's premise), and the result is
/// still `f̂`'s quotient by `V̂_G`.
pub fn quotient<EF: Field>(coeffs: &[EF], ans: &Ans<EF>) -> Vec<EF> {
    let mut q = coeffs.to_vec();
    for &a in &ans.points {
        if q.is_empty() {
            break;
        }
        // q ← q div (X − a): b_{m−2} = c_{m−1}, b_{i−1} = c_i + a·b_i.
        let mut acc = EF::ZERO;
        for c in q.iter_mut().rev() {
            let next = *c + a * acc;
            *c = acc;
            acc = next;
        }
        q.pop();
    }
    q
}

/// The degree correction `DegCor(d⋆, r, f̂, d⋆ − e)` (Def 4.12) on
/// coefficients: `f̂·Σ_{ℓ=0}^{e}(r·X)^ℓ`, of `len + e` coefficients, in
/// linear time: `out_m = r·out_{m−1} + f̂_m − r^{e+1}·f̂_{m−e−1}`, from
/// `(1 − rX)·Σ_{ℓ≤e}(rX)^ℓ = 1 − (rX)^{e+1}`.
pub fn deg_cor<EF: Field>(coeffs: &[EF], r: EF, e: usize) -> Vec<EF> {
    let len = coeffs.len() + e;
    let r_top = r.exp_u64(e as u64) * r;
    let mut out = Vec::with_capacity(len);
    let mut acc = EF::ZERO;
    for m in 0..len {
        acc = acc * r + coeffs.get(m).copied().unwrap_or(EF::ZERO);
        if m > e {
            acc -= r_top * coeffs[m - e - 1];
        }
        out.push(acc);
    }
    out
}

/// The verifier's virtual value `f_i(x)` (spec §12.8, *Verifier*; Defs 4.2
/// and 4.12) at `x ∉ G`, from `g_x = g_i(x)`: with `q = (g_x −
/// Âns(x))/V̂_G(x)`, `q·(1 − (x·r)^{e+1})/(1 − x·r)` if `x·r ≠ 1`, else
/// `q·(e + 1)`, `r = r_comb`, `e = |G_i|`.
///
/// At `x ∈ G` (never reached: STIR's verifier evaluates at points of `L_i`,
/// which `G_i` avoids, §12.8's *Domains*; a debug assertion) the quotient
/// takes Def 4.2's `Fill` value, here `0`, and the result is `0`. `e` is
/// `|G_i|` (§12.8, after deduplication; a debug assertion).
pub fn virtual_value<F: Field, EF: ExtensionField<F>>(
    g_x: EF,
    x: F,
    ans: &Ans<EF>,
    r_comb: EF,
    e: usize,
) -> EF {
    debug_assert_eq!(e, ans.len(), "the degree correction's e is |G|");
    let x = EF::from(x);
    let Some(at) = ans.at(x) else {
        debug_assert!(false, "a virtual value at a point of G");
        return EF::ZERO;
    };
    let q = g_x * at.vanishing_inv - at.sum;
    let xr = x * r_comb;
    match (EF::ONE - xr).try_inverse() {
        Some(inv) => q * (EF::ONE - xr.exp_u64(e as u64) * xr) * inv,
        None => q * (EF::from_usize(e) + EF::ONE),
    }
}
