//! The row encoding and the stage masks (spec §14.6, *The stage layout*,
//! *The first oracle*) against their definitions written out here.
//!
//! - `any_t_positions_are_uniform_over_the_seeds`: exhaustive on the field of
//!   17 elements, every set of `t` points of the domain and every seed, for
//!   `t = 1, 2, 3`; one point more is not uniform.
//! - `encoding_is_the_specified_polynomial`: `encode_rows` at every point of
//!   the domain, base-field rows and extension rows.
//! - `folded_codeword_is_the_folded_rows_codeword`.
//! - `code_switch_states_the_encoding_at_every_point`: for every point of a
//!   stage's domain, the consistency form on the next message is the fold of
//!   the opened column; the out-of-domain form's target is the answer; the
//!   batched claim is the combination of the three families.
//! - `masks_follow_their_definition`: the row masks, the sum and the folded
//!   value of a stage's mask polynomial.

mod common;

use core::fmt::Debug;
use core::iter::{Product, Sum};
use core::ops::{Add, AddAssign, Mul, MulAssign, Neg, Sub, SubAssign};
use std::collections::HashSet;

use common::{bits, eq, pow, random, rng};
use p3_field::{BasedVectorSpace, PrimeCharacteristicRing, PrimeField64, TwoAdicField};
use p3_goldilocks::Goldilocks;
use p3_koala_bear::KoalaBear;
use pq_prover_b::field::{BExt, Gl3, Gl5, Kb5, Kb6, Kb8};
use pq_prover_c::code::{Rows, domain_point, encode_rows, eq_table, eval_row_at, fold_rows};
use pq_prover_c::config::RowLayout;
use pq_prover_c::mask::StageMask;
use pq_prover_c::stage::{Folded, LinearForm, OutOfDomain, next_aux, next_claim, ood_answer};

/// The integers modulo 17, only as a ring: enough for `eval_row_at`.
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq, Hash)]
struct Toy(u8);

const TOY_ORDER: u8 = 17;

impl Add for Toy {
    type Output = Self;
    fn add(self, o: Self) -> Self {
        Self((self.0 + o.0) % TOY_ORDER)
    }
}
impl Sub for Toy {
    type Output = Self;
    fn sub(self, o: Self) -> Self {
        Self((self.0 + TOY_ORDER - o.0) % TOY_ORDER)
    }
}
impl Mul for Toy {
    type Output = Self;
    fn mul(self, o: Self) -> Self {
        Self((u16::from(self.0) * u16::from(o.0) % u16::from(TOY_ORDER)) as u8)
    }
}
impl Neg for Toy {
    type Output = Self;
    fn neg(self) -> Self {
        Self(0) - self
    }
}
impl AddAssign for Toy {
    fn add_assign(&mut self, o: Self) {
        *self = *self + o;
    }
}
impl SubAssign for Toy {
    fn sub_assign(&mut self, o: Self) {
        *self = *self - o;
    }
}
impl MulAssign for Toy {
    fn mul_assign(&mut self, o: Self) {
        *self = *self * o;
    }
}
impl Sum for Toy {
    fn sum<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self(0), Add::add)
    }
}
impl Product for Toy {
    fn product<I: Iterator<Item = Self>>(iter: I) -> Self {
        iter.fold(Self(1), Mul::mul)
    }
}
impl PrimeCharacteristicRing for Toy {
    /// The trait asks for a field; nothing here converts from it.
    type PrimeSubfield = KoalaBear;
    const ZERO: Self = Self(0);
    const ONE: Self = Self(1);
    const TWO: Self = Self(2);
    const NEG_ONE: Self = Self(TOY_ORDER - 1);
    fn from_prime_subfield(_: KoalaBear) -> Self {
        unimplemented!("not used")
    }
}

/// The coset `3·⟨2⟩` of the field of 17 elements: 8 points, none of them 0.
fn toy_domain() -> Vec<Toy> {
    (0..8).map(|i| Toy(3) * pow(Toy(2), i)).collect()
}

/// Every vector of `t` elements.
fn toy_vectors(t: usize) -> Vec<Vec<Toy>> {
    (0..usize::from(TOY_ORDER).pow(t as u32))
        .map(|mut n| {
            (0..t)
                .map(|_| {
                    let digit = Toy((n % usize::from(TOY_ORDER)) as u8);
                    n /= usize::from(TOY_ORDER);
                    digit
                })
                .collect()
        })
        .collect()
}

/// The number of distinct answers at `points` over every seed of `t`
/// elements, the message and the masks fixed.
fn toy_answers(t: usize, points: &[Toy]) -> usize {
    let row = |seed: Vec<Toy>| Rows {
        main: vec![Toy(5), Toy(11)],
        aux: vec![Toy(7)],
        mask: vec![Toy(16), Toy(2)],
        seed,
    };
    toy_vectors(t)
        .into_iter()
        .map(|seed| {
            let row = row(seed);
            points.iter().map(|&x| eval_row_at(&row, x)).collect()
        })
        .collect::<HashSet<Vec<Toy>>>()
        .len()
}

/// The `17^t` seeds give `17^t` distinct answers at any `t` points, that is
/// every vector of `17^t` exactly once.
#[test]
fn any_t_positions_are_uniform_over_the_seeds() {
    let domain = toy_domain();
    assert_eq!(domain.iter().collect::<HashSet<_>>().len(), 8);
    for t in 1..=3usize {
        let all = usize::from(TOY_ORDER).pow(t as u32);
        let mut sets = 0;
        for set in 0u32..1 << domain.len() {
            let points: Vec<Toy> = (0..domain.len())
                .filter(|i| set >> i & 1 == 1)
                .map(|i| domain[i])
                .collect();
            if points.len() == t {
                assert_eq!(toy_answers(t, &points), all, "t = {t}, points {points:?}");
                sets += 1;
            }
        }
        assert_eq!(sets, [8, 28, 56][t - 1]);
        // One point more than the seed: 17^t answers of 17^(t + 1).
        assert!(toy_answers(t, &domain[..=t]) < all * usize::from(TOY_ORDER));
    }
}

/// Row `b`'s polynomial at `x`, term by term as §14.6 writes it.
fn specified<F, T>(l: &RowLayout, rows: &Rows<T>, b: usize, x: F) -> T
where
    F: PrimeField64,
    T: PrimeCharacteristicRing + Copy + Mul<F, Output = T>,
{
    let mut acc = T::ZERO;
    for j in 0..l.seed {
        acc += rows.seed[b * l.seed + j] * pow(x, j);
    }
    for j in 0..l.mask {
        acc += rows.mask[b * l.mask + j] * pow(x, l.seed + j);
    }
    for j in 0..l.main {
        acc += rows.main[b * l.main + j] * pow(x, l.seed + l.mask + j);
    }
    for j in 0..l.aux {
        acc += rows.aux[b * l.aux + j] * pow(x, l.seed + l.mask + l.main + j);
    }
    acc
}

fn random_rows<F: PrimeField64, T: BasedVectorSpace<F>>(
    l: &RowLayout,
    count: usize,
    seed: u64,
) -> Rows<T> {
    let mut r = rng(seed);
    Rows {
        main: random::<F, T>(&mut r, count * l.main),
        aux: random::<F, T>(&mut r, count * l.aux),
        mask: random::<F, T>(&mut r, count * l.mask),
        seed: random::<F, T>(&mut r, count * l.seed),
    }
}

/// Row `b` of `rows` alone.
fn one_row<T: Copy>(l: &RowLayout, rows: &Rows<T>, b: usize) -> Rows<T> {
    let part = |v: &[T], len: usize| v[b * len..(b + 1) * len].to_vec();
    Rows {
        main: part(&rows.main, l.main),
        aux: part(&rows.aux, l.aux),
        mask: part(&rows.mask, l.mask),
        seed: part(&rows.seed, l.seed),
    }
}

/// The column of the codeword matrix at the domain's natural index `x`.
fn column<F: PrimeField64, T: BasedVectorSpace<F>>(
    values: &[F],
    width: usize,
    log_domain: usize,
    x: usize,
) -> Vec<T> {
    let stored = x.reverse_bits() >> (usize::BITS as usize - log_domain);
    values[stored * width..(stored + 1) * width]
        .chunks(T::DIMENSION)
        .map(|c| T::from_basis_coefficients_fn(|i| c[i]))
        .collect()
}

fn encoding<F, T>(l: RowLayout, log_fold: usize, log_domain: usize)
where
    F: TwoAdicField + PrimeField64,
    T: BasedVectorSpace<F>
        + PrimeCharacteristicRing
        + Copy
        + PartialEq
        + Debug
        + Mul<F, Output = T>
        + p3_field::Algebra<F>,
{
    let count = 1 << log_fold;
    let rows = random_rows::<F, T>(&l, count, 1);
    let word = encode_rows::<F, T>(&l, &rows, log_domain);
    assert_eq!(word.width, count * T::DIMENSION);
    assert_eq!(word.values.len(), word.width << log_domain);
    let omega = F::two_adic_generator(log_domain);
    for x in 0..1 << log_domain {
        let point = F::GENERATOR * pow(omega, x);
        assert_eq!(domain_point::<F>(log_domain, x), point);
        let got: Vec<T> = column(&word.values, word.width, log_domain, x);
        for (b, &value) in got.iter().enumerate() {
            assert_eq!(value, specified(&l, &rows, b, point), "row {b} at {x}");
            assert_eq!(value, eval_row_at(&one_row(&l, &rows, b), point));
        }
    }
}

#[test]
fn encoding_is_the_specified_polynomial() {
    let l = |main, aux, mask, seed| RowLayout {
        main,
        aux,
        mask,
        seed,
    };
    encoding::<Goldilocks, Goldilocks>(l(16, 5, 6, 4), 2, 6);
    encoding::<KoalaBear, KoalaBear>(l(8, 3, 10, 2), 3, 5);
    // A row of exactly m coefficients.
    encoding::<KoalaBear, KoalaBear>(l(8, 3, 3, 2), 1, 4);
    encoding::<Goldilocks, Gl3>(l(16, 5, 2, 4), 2, 6);
    encoding::<KoalaBear, Kb5>(l(1, 3, 2, 3), 1, 5);
}

fn folding<F, T, EF>()
where
    F: TwoAdicField + PrimeField64,
    T: BasedVectorSpace<F> + Copy,
    EF: BExt<F> + p3_field::Algebra<T>,
{
    let l = RowLayout {
        main: 8,
        aux: 3,
        mask: 4,
        seed: 3,
    };
    let (log_fold, log_domain) = (3, 6);
    let rows = random_rows::<F, T>(&l, 1 << log_fold, 2);
    let gamma: Vec<EF> = random::<F, EF>(&mut rng(3), log_fold);
    let table = eq_table(&gamma);
    for (b, &e) in table.iter().enumerate() {
        assert_eq!(e, eq(b, &gamma), "row {b}");
    }
    let folded = Rows {
        main: fold_rows(&rows.main, &table),
        aux: fold_rows(&rows.aux, &table),
        mask: fold_rows(&rows.mask, &table),
        seed: fold_rows(&rows.seed, &table),
    };
    for (j, &f) in folded.main.iter().enumerate() {
        let naive: EF = (0..1 << log_fold)
            .map(|b| eq(b, &gamma) * rows.main[b * l.main + j])
            .sum();
        assert_eq!(f, naive);
    }
    let word = encode_rows::<F, T>(&l, &rows, log_domain);
    for x in 0..1 << log_domain {
        let col: Vec<T> = column(&word.values, word.width, log_domain, x);
        assert_eq!(
            fold_rows(&col, &table),
            [eval_row_at(&folded, domain_point::<F>(log_domain, x))],
            "point {x}"
        );
    }
}

#[test]
fn folded_codeword_is_the_folded_rows_codeword() {
    folding::<Goldilocks, Goldilocks, Gl3>();
    folding::<Goldilocks, Gl3, Gl3>();
    folding::<KoalaBear, KoalaBear, Kb6>();
    folding::<KoalaBear, Kb6, Kb6>();
}

/// The next message's forms as §14.6 writes them (*The stages*, step d):
/// `main`'s coefficients, then those of `v̄`, `s̄`, `r̄` and the pad.
struct SpecifiedForms<'a, EF> {
    l: RowLayout,
    folded: &'a Folded<EF>,
    ood: &'a OutOfDomain<EF>,
}

impl<EF: PrimeCharacteristicRing + Copy> SpecifiedForms<'_, EF> {
    fn concat(parts: [Vec<EF>; 5]) -> Vec<EF> {
        parts.concat()
    }

    fn sumcheck(&self) -> Vec<EF> {
        Self::concat([
            self.folded.form.main.clone(),
            self.folded.form.aux.clone(),
            self.folded.mask_form.clone(),
            vec![EF::ZERO; self.l.seed],
            vec![EF::ZERO; self.ood.pad_form.len()],
        ])
    }

    fn out_of_domain(&self) -> Vec<EF> {
        let l = &self.l;
        let z = self.ood.point;
        let mut out: Vec<EF> = (0..l.main).map(|j| pow(z, j)).collect();
        out.extend((0..l.aux + l.mask + l.seed).map(|j| pow(z, l.main + j)));
        out.extend(&self.ood.pad_form);
        out
    }

    fn consistency(&self, h: EF) -> Vec<EF> {
        let RowLayout {
            main,
            aux,
            mask,
            seed,
        } = self.l;
        Self::concat([
            (0..main).map(|j| pow(h, seed + mask + j)).collect(),
            (0..aux).map(|j| pow(h, seed + mask + main + j)).collect(),
            (0..mask).map(|j| pow(h, seed + j)).collect(),
            (0..seed).map(|j| pow(h, j)).collect(),
            vec![EF::ZERO; self.ood.pad_form.len()],
        ])
    }
}

fn dot<EF: PrimeCharacteristicRing + Copy>(a: &[EF], b: &[EF]) -> EF {
    assert_eq!(a.len(), b.len());
    a.iter().zip(b).fold(EF::ZERO, |acc, (&a, &b)| acc + a * b)
}

fn code_switch<F, T, EF>(mask: usize)
where
    F: TwoAdicField + PrimeField64,
    T: BasedVectorSpace<F> + Copy,
    EF: BExt<F> + p3_field::Algebra<T>,
{
    let l = RowLayout {
        main: 8,
        aux: 3,
        mask,
        seed: 4,
    };
    let (log_fold, log_domain, pad_len) = (2, 6, 3);
    let mut r = rng(4);
    let rows = random_rows::<F, T>(&l, 1 << log_fold, 5);
    let word = encode_rows::<F, T>(&l, &rows, log_domain);
    let gamma: Vec<EF> = random::<F, EF>(&mut r, log_fold);
    let table = eq_table(&gamma);
    let row = Rows {
        main: fold_rows(&rows.main, &table),
        aux: fold_rows(&rows.aux, &table),
        mask: fold_rows(&rows.mask, &table),
        seed: fold_rows(&rows.seed, &table),
    };
    let pad: Vec<EF> = random::<F, EF>(&mut r, pad_len);
    let aux = next_aux(&row, &pad);
    assert_eq!(aux.len(), l.aux + l.mask + l.seed + pad_len);
    let message = [row.main.clone(), aux].concat();

    // An honest stage claim with arbitrary forms.
    let form = LinearForm {
        main: random::<F, EF>(&mut r, l.main),
        aux: random::<F, EF>(&mut r, l.aux),
    };
    let mask_form: Vec<EF> = random::<F, EF>(&mut r, l.mask);
    let value = dot(&form.main, &row.main) + dot(&form.aux, &row.aux) + dot(&mask_form, &row.mask);
    let folded = Folded {
        gamma,
        form,
        mask_form,
        value,
    };
    let point = random::<F, EF>(&mut r, 1)[0];
    let pad_form: Vec<EF> = random::<F, EF>(&mut r, pad_len);
    let answer = ood_answer(&row, &pad, point, &pad_form);
    let ood = OutOfDomain {
        point,
        pad_form,
        answer,
    };
    let forms = SpecifiedForms {
        l,
        folded: &folded,
        ood: &ood,
    };
    assert_eq!(dot(&forms.sumcheck(), &message), value);
    assert_eq!(dot(&forms.out_of_domain(), &message), answer);

    let rho = random::<F, EF>(&mut r, 1)[0];
    let mut expected: Vec<EF> = forms
        .sumcheck()
        .iter()
        .zip(forms.out_of_domain())
        .map(|(&a, b)| a + rho * b)
        .collect();
    let mut target = value + rho * answer;
    let mut columns = Vec::new();
    for x in 0..1 << log_domain {
        let col: Vec<T> = column(&word.values, word.width, log_domain, x);
        let opened = fold_rows(&col, &table)[0];
        let h = domain_point::<F>(log_domain, x);
        let consistency = forms.consistency(EF::from(h));
        assert_eq!(dot(&consistency, &message), opened, "point {x}");
        let power = pow(rho, 2 + x);
        for (e, c) in expected.iter_mut().zip(&consistency) {
            *e += power * *c;
        }
        target += power * opened;
        columns.push((h, opened));
    }
    let next = next_claim(&l, &folded, &ood, &columns, rho);
    assert_eq!([next.form.main, next.form.aux].concat(), expected);
    assert_eq!(next.value, target);
}

#[test]
fn code_switch_states_the_encoding_at_every_point() {
    code_switch::<Goldilocks, Goldilocks, Gl3>(6);
    code_switch::<Goldilocks, Gl3, Gl3>(2);
    code_switch::<KoalaBear, KoalaBear, Kb5>(10);
    code_switch::<KoalaBear, Kb5, Kb5>(2);
}

/// `ŝ_e(x) = Σ_j σ_{j,e}·x_{j+1}···x_k`.
fn mask_at<EF: PrimeCharacteristicRing + Copy>(sigma: &[[EF; 2]], e: usize, x: &[EF]) -> EF {
    (0..=x.len()).fold(EF::ZERO, |acc, j| {
        acc + sigma[j][e] * x[j..].iter().fold(EF::ONE, |p, &v| p * v)
    })
}

fn masks<F: PrimeField64, EF: BExt<F>>() {
    for k in 1..=4 {
        let mut r = rng(k as u64);
        let flat: Vec<EF> = random::<F, EF>(&mut r, 2 * (k + 1));
        let sigma: Vec<[EF; 2]> = flat.chunks(2).map(|c| [c[0], c[1]]).collect();
        let mask = StageMask::new(sigma.clone());
        let mut sum = EF::ZERO;
        let rows = mask.rows();
        assert_eq!(rows.len(), 1 << k);
        for (b, row) in rows.iter().enumerate() {
            let x: Vec<EF> = bits(b, k).into_iter().map(EF::from_usize).collect();
            assert_eq!(row[0], mask_at(&sigma, 0, &x), "row {b}");
            assert_eq!(row[1], mask_at(&sigma, 1, &x), "row {b}");
            sum += row[0] + row[1] * x.iter().copied().sum::<EF>();
        }
        assert_eq!(mask.sum(), sum);
        let gamma: Vec<EF> = random::<F, EF>(&mut r, k);
        let folded = mask.at(&gamma);
        for e in 0..2 {
            assert_eq!(folded[e], mask_at(&sigma, e, &gamma));
            let by_rows: EF = (0..1 << k).map(|b| eq(b, &gamma) * rows[b][e]).sum();
            assert_eq!(folded[e], by_rows, "ŝ_e is multilinear");
        }
    }
}

#[test]
fn masks_follow_their_definition() {
    masks::<Goldilocks, Gl3>();
    masks::<Goldilocks, Gl5>();
    masks::<KoalaBear, Kb5>();
    masks::<KoalaBear, Kb6>();
    masks::<KoalaBear, Kb8>();
}
