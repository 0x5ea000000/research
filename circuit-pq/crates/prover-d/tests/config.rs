//! The configuration: the named sets, the refusals, the calculator and the size
//! model, through the public entry points.

use pq_prover_d::DConfig;
use pq_prover_d::DProof;
use pq_prover_d::circuit::instance::Instance;
use pq_prover_d::circuit::tracer::Tracer;
use pq_prover_d::config::{DParams, NamedSet, Refusal, Shape, named, named_sets};
use pq_prover_d::security::{Grid, REQUIRED_BITS, Regime, assess, tune};
use pq_prover_d::size;
use rand::rngs::StdRng;
use rand::{Rng, RngExt, SeedableRng};

/// The shape each named set was tuned at, by its name's prefix: the
/// tracer, PoL, PoL's neighbour half, ZKTransfer and PoQ.
fn shape_of(set: &NamedSet) -> Shape {
    match set.name.split('/').next().unwrap() {
        "tracer" => Shape::of(&Tracer::instance()),
        "pol" => Shape {
            log_half: 21,
            witness_len: pq_prover_d::circuit::pol::WITNESS_BITS.div_ceil(64),
        },
        "pol-22" => Shape {
            log_half: 22,
            witness_len: (1 << 16) - pq_prover_d::ring_switch::MASK,
        },
        "transfer" => Shape {
            log_half: 22,
            witness_len: pq_prover_d::circuit::transfer::WITNESS_BITS.div_ceil(64),
        },
        "poq" => Shape {
            log_half: 21,
            witness_len: pq_prover_d::circuit::poq::WITNESS_BITS.div_ceil(64),
        },
        s => panic!("no shape for {s}"),
    }
}

/// Every named set reaches 128 composed bits in its regime, with every term
/// at 129 algebraic bits, and passes the zero-knowledge checks, the salt
/// rule included.
#[test]
fn named_sets_reach_128_bits_with_zero_knowledge() {
    let sets = named_sets();
    assert_eq!(sets.len(), 15);
    for set in &sets {
        let r = assess(&shape_of(set), &set.params, set.regime).unwrap();
        assert!(
            r.passes_128 && r.composed_bits == 128.0,
            "{}: {:.3} bits",
            set.name,
            r.algebraic_bits
        );
        assert!(
            r.terms.iter().all(|t| t.bits >= REQUIRED_BITS),
            "{}",
            set.name
        );
        assert!(
            r.zk.salt_ok && r.zk.passes_128 && r.zk.salt_margin >= 128.0,
            "{}",
            set.name
        );
        // One fewer query at any stage falls short: the sets are tight.
        for i in 0..set.params.stages.len() {
            let mut p = set.params.clone();
            p.stages[i].queries -= 1;
            assert!(
                !assess(&shape_of(set), &p, set.regime).unwrap().passes_128,
                "{} stage {}",
                set.name,
                i + 1
            );
        }
    }
}

/// The named sets are the search's choice on the default grid.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: the whole search grid")]
fn named_sets_are_the_tuners_choice() {
    for set in named_sets() {
        let t = tune(&shape_of(&set), set.regime, &Grid::default()).expect("feasible");
        assert_eq!(t.params, set.params, "{}", set.name);
    }
}

/// A configuration that is not a named set is refused before any
/// commitment, whatever its level; so is a named set on an instance of
/// another half.
#[test]
fn other_configurations_are_refused() {
    let shape = Shape::of(&Tracer::instance());
    // The test parameters are far below 128 bits and are refused.
    assert!(
        !assess(&shape, &DParams::test(), Regime::Conjectured)
            .unwrap()
            .passes_128
    );
    assert_eq!(Tracer::new(DParams::test()).err(), Some(Refusal::NotNamed));
    // A named set with one query fewer is below 128 bits and refused.
    let mut weak = named("tracer/conjectured").unwrap().params;
    weak.stages[0].queries -= 1;
    assert!(
        !assess(&shape, &weak, Regime::Conjectured)
            .unwrap()
            .passes_128
    );
    assert_eq!(Tracer::new(weak).err(), Some(Refusal::NotNamed));
    // Less grinding, too.
    let mut weak = named("tracer/proven-udr").unwrap().params;
    weak.stages[0].pow -= 1;
    assert_eq!(Tracer::new(weak).err(), Some(Refusal::NotNamed));
    // PoL's sets are not the tracer's.
    assert_eq!(
        Tracer::new(named("pol/conjectured").unwrap().params).err(),
        Some(Refusal::NotNamed)
    );
    for name in [
        "tracer/proven-udr",
        "tracer/proven-jb",
        "tracer/conjectured",
    ] {
        assert!(Tracer::new(named(name).unwrap().params).is_ok(), "{name}");
    }
    // A named set on an instance where it falls short: PoL's half 2^22 with
    // a one-bit witness has shorter rows, so a higher rate, so too few
    // queries in proven-UDR.
    let tiny = Instance {
        log_half: 22,
        num_public: 0,
        num_witness: 1,
        rows: vec![],
    };
    let udr = named("pol-22/proven-udr").unwrap().params;
    assert!(
        !assess(&Shape::of(&tiny), &udr, Regime::ProvenUdr)
            .unwrap()
            .passes_128
    );
    assert_eq!(
        DConfig::new("tiny", tiny, udr, 0).err(),
        Some(Refusal::Insecure)
    );
}

/// The opened leaves and siblings of each stage of a proof.
fn counts(config: &DConfig, bytes: &[u8]) -> (Vec<usize>, Vec<usize>) {
    let p = DProof::from_bytes(config.dims(), bytes).unwrap();
    let mut openings: Vec<_> = p.iopp.switches.iter().map(|s| &s.opening).collect();
    openings.push(&p.iopp.last.base.opening);
    (
        openings.iter().map(|o| o.leaves.len()).collect(),
        openings.iter().map(|o| o.siblings.len()).collect(),
    )
}

/// Checks `proofs` of `key` against the size model: each exactly given its
/// counts, their mean within 1% of the expectation. Returns (mean, expected).
fn check_sizes(name: &str, config: &DConfig, proofs: &[Vec<u8>]) -> (f64, f64) {
    let (nvar, salt) = (config.dims().nvar(), config.params().salt_elems);
    for p in proofs {
        let (l, s) = counts(config, p);
        assert_eq!(
            p.len(),
            size::bytes_with(nvar, &config.dims().stages, salt, &l, &s),
            "{name}: the layout"
        );
    }
    let mean = proofs.iter().map(|p| p.len() as f64).sum::<f64>() / proofs.len() as f64;
    let expected = size::expected(nvar, &config.dims().stages, salt).total;
    eprintln!(
        "{name}: measured mean {mean:.0} B over {} proofs, predicted {expected:.0} B ({:+.2}%)",
        proofs.len(),
        100.0 * (mean / expected - 1.0)
    );
    assert!(
        (mean / expected - 1.0).abs() < 0.01,
        "{name}: {mean} against {expected}"
    );
    (mean, expected)
}

/// `f(0), …, f(n − 1)` on `n` threads.
fn parallel<T: Send>(n: usize, f: impl Fn(usize) -> T + Sync) -> Vec<T> {
    std::thread::scope(|s| {
        let f = &f;
        let handles: Vec<_> = (0..n).map(|i| s.spawn(move || f(i))).collect();
        handles.into_iter().map(|h| h.join().unwrap()).collect()
    })
}

/// Predicted bytes equal measured tracer proofs within 1% (the mean of 32
/// proofs per named set, whose openings vary by about 0.4% a proof), and
/// every proof verifies.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves at a named set")]
fn tracer_sizes_match_the_model() {
    for name in [
        "tracer/proven-udr",
        "tracer/proven-jb",
        "tracer/conjectured",
    ] {
        let t = Tracer::new(named(name).unwrap().params).unwrap();
        let proofs = parallel(32, |i| {
            let mut block = [0u8; 64];
            StdRng::seed_from_u64(i as u64).fill_bytes(&mut block);
            let hash = *blake3::hash(&block).as_bytes();
            let (publics, witness) = Tracer::assignment(&hash, &block);
            let msg = [i as u8; 32];
            let proof = t
                .config
                .prove_with_entropy(&publics, &witness, &msg, || Ok(msg))
                .unwrap()
                .bytes;
            assert_eq!(t.config.verify(&publics, &msg, &proof), Ok(()), "{name}");
            proof
        });
        check_sizes(name, &t.config, &proofs);
    }
}

/// A PoL-sized instance (half 2^21, PoL's witness bits and 1,920
/// public bits) with a synthetic constraint system: no
/// constraint, so any witness satisfies it, and a proof's size depends on
/// the dimensions and the configuration only. Four proofs per regime, their
/// mean within 1%.
#[test]
#[cfg_attr(debug_assertions, ignore = "release only: proves at a named set")]
fn pol_sized_proofs_match_the_model() {
    let mut rng = StdRng::seed_from_u64(5);
    let inst = Instance {
        log_half: 21,
        num_public: 1920,
        num_witness: pq_prover_d::circuit::pol::WITNESS_BITS,
        rows: vec![],
    };
    let publics: Vec<bool> = (0..inst.num_public).map(|_| rng.random()).collect();
    let witness: Vec<bool> = (0..inst.num_witness).map(|_| rng.random()).collect();
    for name in ["pol/proven-udr", "pol/proven-jb", "pol/conjectured"] {
        let config = DConfig::new(
            "synthetic pol-sized",
            inst.clone(),
            named(name).unwrap().params,
            32,
        )
        .unwrap();
        let proofs = parallel(4, |i| {
            let msg = [i as u8; 32];
            let proof = config
                .prove_with_entropy(&publics, &witness, &msg, || Ok(msg))
                .unwrap()
                .bytes;
            assert_eq!(config.verify(&publics, &msg, &proof), Ok(()), "{name}");
            proof
        });
        check_sizes(name, &config, &proofs);
    }
}
