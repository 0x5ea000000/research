//! Test vectors (spec §9): honest instances of PoL, ZKTransfer and PoQ with
//! their outputs, as JSON files, one directory per suite. The files name the
//! suite of the statements (`Suite::STATEMENT_NAME`): a mixed suite, whose
//! statements are its RPO parent's, writes and reads its parent's vectors.
//! Next to them, in files of their own, honest ZKTransfers with inactive
//! slots and instances that the statements reject ([`Supplement`]).
//!
//! Every field element is written as its canonical integer (`[0, p)`) in a
//! decimal string, through this module's own encoding, never through Plonky3's
//! serde (which writes the internal form, Montgomery on KoalaBear). Reading
//! rejects a value `≥ p` instead of reducing it, as every decoder (spec §2).

use std::fs;
use std::io;
use std::path::Path;

use num_bigint::BigUint;
use p3_field::PrimeField64;
use pq_primitives::{Digest, MerklePath, Suite};
use rand::SeedableRng;
use rand::rngs::Xoshiro256PlusPlus;
use serde_json::{Map, Value};

use crate::pol::{PolOutputs, PolPublic, PolWitness, build_pol, check_pol};
use crate::poq::{PoqPolBranch, PoqPublic, PoqWitness, QuotaRole, build_poq, check_poq};
use crate::transfer::{
    MAX_INPUTS, MAX_OUTPUTS, TransferInput, TransferOutput, TransferOutputs, TransferPublic,
    TransferWitness, build_transfer, check_transfer,
};

mod supplement;

pub use supplement::{
    Rejected, RejectedPol, RejectedPoq, RejectedTransfer, Supplement, generate_supplement,
    read_supplement, write_supplement,
};

/// The seed of the committed vectors.
pub const SEED: u64 = 1;

/// The PoQ roles, in the order of the PoQ vectors.
pub const POQ_ROLES: [QuotaRole; 3] = [QuotaRole::Core, QuotaRole::Leader, QuotaRole::Pow];

/// An instance and the outputs the statement gives it.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Case<P, W, O> {
    pub public: P,
    pub witness: W,
    pub outputs: O,
}

pub type PolCase<F> = Case<PolPublic<F>, PolWitness<F>, PolOutputs<F>>;
pub type TransferCase<F> = Case<TransferPublic<F>, TransferWitness<F>, TransferOutputs<F>>;
/// The output of PoQ is the key nullifier.
pub type PoqCase<F> = Case<PoqPublic<F>, PoqWitness<F>, Digest<F>>;

/// The vectors of one suite.
#[derive(Clone, PartialEq, Eq, Debug)]
pub struct Vectors<F> {
    pub seed: u64,
    pub pol: PolCase<F>,
    /// Four active inputs and eight active outputs.
    pub transfer: TransferCase<F>,
    /// One case per role, in the order of [`POQ_ROLES`].
    pub poq: [PoqCase<F>; 3],
}

/// The vectors of `S` for `seed`. Each relation draws from its own
/// `Xoshiro256PlusPlus::seed_from_u64(seed)`; the three PoQ cases draw in
/// turn from one generator.
pub fn generate<S: Suite>(seed: u64) -> Vectors<S::F> {
    let rng = || Xoshiro256PlusPlus::seed_from_u64(seed);
    let (_, public, witness) = build_pol::<S>(&mut rng());
    let outputs = check_pol::<S>(&public, &witness).expect("honest PoL");
    let pol = Case {
        public,
        witness,
        outputs,
    };
    let (_, public, witness) = build_transfer::<S>(&mut rng(), MAX_INPUTS, MAX_OUTPUTS);
    let outputs = check_transfer::<S>(&public, &witness).expect("honest ZKTransfer");
    let transfer = Case {
        public,
        witness,
        outputs,
    };
    let mut poq_rng = rng();
    let poq = POQ_ROLES.map(|role| {
        let (public, witness) = build_poq::<S>(&mut poq_rng, role);
        let outputs = check_poq::<S>(&public, &witness).expect("honest PoQ");
        Case {
            public,
            witness,
            outputs,
        }
    });
    Vectors {
        seed,
        pol,
        transfer,
        poq,
    }
}

/// Writes the vectors of `S` for `seed` to `dir/{pol,transfer,poq}.json`,
/// creating `dir` if needed.
pub fn write_vectors<S: Suite>(dir: &Path, seed: u64) -> io::Result<()> {
    let v = generate::<S>(seed);
    fs::create_dir_all(dir)?;
    write_file::<S, _>(dir, "pol", seed, std::slice::from_ref(&v.pol))?;
    write_file::<S, _>(dir, "transfer", seed, std::slice::from_ref(&v.transfer))?;
    write_file::<S, _>(dir, "poq", seed, &v.poq)
}

/// Reads the vectors of `S` from `dir`. Fails with `InvalidData` on a file of
/// another suite (than `S::STATEMENT_NAME`) or relation, unknown or missing
/// keys, a value that is not a canonical decimal string (or lowercase hex for
/// bytes), an integer out of its type's range, a field element `≥ p` (not
/// reduced), another number of cases, PoQ roles out of order, or seeds that
/// differ between the files. A witness of another shape (lengths) is read as
/// is: the checkers reject it.
pub fn read_vectors<S: Suite>(dir: &Path) -> io::Result<Vectors<S::F>> {
    let (seed, [pol]) = read_file::<S, _, 1>(dir, "pol")?;
    let (transfer_seed, [transfer]) = read_file::<S, _, 1>(dir, "transfer")?;
    let (poq_seed, poq) = read_file::<S, PoqCase<S::F>, 3>(dir, "poq")?;
    let invalid = |msg: String| io::Error::new(io::ErrorKind::InvalidData, msg);
    if transfer_seed != seed || poq_seed != seed {
        return Err(invalid(format!(
            "{}: the files have different seeds",
            dir.display()
        )));
    }
    let roles = poq.each_ref().map(|c| c.witness.role);
    if roles != POQ_ROLES {
        return Err(invalid(format!("{}: PoQ roles {roles:?}", dir.display())));
    }
    Ok(Vectors {
        seed,
        pol,
        transfer,
        poq,
    })
}

fn write_file<S: Suite, T: Json>(
    dir: &Path,
    relation: &str,
    seed: u64,
    cases: &[T],
) -> io::Result<()> {
    let mut m = Map::new();
    m.insert("suite".into(), Value::String(S::STATEMENT_NAME.into()));
    m.insert("relation".into(), Value::String(relation.into()));
    m.insert("seed".into(), seed.to_json());
    m.insert(
        "cases".into(),
        Value::Array(cases.iter().map(Json::to_json).collect()),
    );
    let mut text = serde_json::to_string_pretty(&Value::Object(m))?;
    text.push('\n');
    fs::write(dir.join(format!("{relation}.json")), text)
}

fn read_file<S: Suite, T: Json, const N: usize>(
    dir: &Path,
    relation: &str,
) -> io::Result<(u64, [T; N])> {
    let path = dir.join(format!("{relation}.json"));
    let invalid = |msg: String| {
        io::Error::new(
            io::ErrorKind::InvalidData,
            format!("{}: {msg}", path.display()),
        )
    };
    let value: Value = serde_json::from_str(&fs::read_to_string(&path)?)?;
    let m = object(&value, &["suite", "relation", "seed", "cases"]).map_err(invalid)?;
    let tag = |key: &str, expected: &str| match field(m, key)?.as_str() {
        Some(s) if s == expected => Ok(()),
        _ => Err(format!("{key} is not {expected:?}")),
    };
    tag("suite", S::STATEMENT_NAME).map_err(invalid)?;
    tag("relation", relation).map_err(invalid)?;
    let seed = field(m, "seed")
        .and_then(u64::from_json)
        .map_err(|e| invalid(format!("seed: {e}")))?;
    let cases = field(m, "cases")
        .and_then(<[T; N]>::from_json)
        .map_err(|e| invalid(format!("cases: {e}")))?;
    Ok((seed, cases))
}

// ---------------------------------------------------------------- encoding

type R<T> = Result<T, String>;

/// The JSON encoding of a vector item: integers and field elements as
/// decimal strings, bytes as lowercase hex, booleans as booleans.
trait Json: Sized {
    fn to_json(&self) -> Value;
    fn from_json(v: &Value) -> R<Self>;
}

/// `v` as an object with no key outside `keys`.
fn object<'a>(v: &'a Value, keys: &[&str]) -> R<&'a Map<String, Value>> {
    let m = v.as_object().ok_or("expected an object")?;
    match m.keys().find(|k| !keys.contains(&k.as_str())) {
        Some(k) => Err(format!("unknown key {k:?}")),
        None => Ok(m),
    }
}

fn field<'a>(m: &'a Map<String, Value>, key: &str) -> R<&'a Value> {
    m.get(key).ok_or_else(|| format!("missing key {key:?}"))
}

/// `v` as a canonical decimal string: digits only, no leading zero.
fn decimal(v: &Value) -> R<&str> {
    let s = v.as_str().ok_or("expected a decimal string")?;
    let canonical =
        !s.is_empty() && s.bytes().all(|b| b.is_ascii_digit()) && (s == "0" || !s.starts_with('0'));
    if canonical {
        Ok(s)
    } else {
        Err(format!("{s:?} is not a canonical decimal integer"))
    }
}

fn array(v: &Value) -> R<&Vec<Value>> {
    v.as_array().ok_or_else(|| "expected an array".into())
}

/// A field element: its canonical integer.
fn elem_to_json<F: PrimeField64>(x: &F) -> Value {
    Value::String(x.as_canonical_u64().to_string())
}

/// A field element from its canonical integer; `≥ p` is rejected.
fn elem_from_json<F: PrimeField64>(v: &Value) -> R<F> {
    let s = decimal(v)?;
    match s.parse::<u64>() {
        Ok(x) if x < F::ORDER_U64 => Ok(F::from_u64(x)),
        _ => Err(format!("{s} is not below p = {}", F::ORDER_U64)),
    }
}

fn elems_to_json<F: PrimeField64>(xs: &[F]) -> Value {
    Value::Array(xs.iter().map(elem_to_json).collect())
}

fn elems_from_json<F: PrimeField64>(v: &Value) -> R<Vec<F>> {
    array(v)?
        .iter()
        .enumerate()
        .map(|(i, x)| elem_from_json(x).map_err(|e| format!("[{i}]: {e}")))
        .collect()
}

fn hex_to_json<const N: usize>(b: &[u8; N]) -> Value {
    Value::String(b.iter().map(|x| format!("{x:02x}")).collect())
}

fn hex_from_json<const N: usize>(v: &Value) -> R<[u8; N]> {
    let s = v.as_str().ok_or("expected a hex string")?;
    let valid = s.len() == 2 * N && s.bytes().all(|b| matches!(b, b'0'..=b'9' | b'a'..=b'f'));
    if !valid {
        return Err(format!("{s:?} is not {N} bytes of lowercase hex"));
    }
    let mut out = [0u8; N];
    for (i, byte) in out.iter_mut().enumerate() {
        *byte = u8::from_str_radix(&s[2 * i..2 * i + 2], 16).expect("hex digits");
    }
    Ok(out)
}

impl Json for bool {
    fn to_json(&self) -> Value {
        Value::Bool(*self)
    }
    fn from_json(v: &Value) -> R<Self> {
        v.as_bool().ok_or_else(|| "expected a boolean".into())
    }
}

macro_rules! json_uint {
    ($($t:ty),*) => {$(
        impl Json for $t {
            fn to_json(&self) -> Value {
                Value::String(self.to_string())
            }
            fn from_json(v: &Value) -> R<Self> {
                let s = decimal(v)?;
                s.parse().map_err(|_| format!("{s} is out of range of {}", stringify!($t)))
            }
        }
    )*};
}

json_uint!(u32, u64, u128);

impl Json for BigUint {
    fn to_json(&self) -> Value {
        Value::String(self.to_string())
    }
    fn from_json(v: &Value) -> R<Self> {
        let s = decimal(v)?;
        Ok(BigUint::parse_bytes(s.as_bytes(), 10).expect("decimal digits"))
    }
}

impl<F: PrimeField64> Json for Digest<F> {
    fn to_json(&self) -> Value {
        elems_to_json(&self.0)
    }
    fn from_json(v: &Value) -> R<Self> {
        elems_from_json(v).map(Digest)
    }
}

impl<T: Json> Json for Vec<T> {
    fn to_json(&self) -> Value {
        Value::Array(self.iter().map(Json::to_json).collect())
    }
    fn from_json(v: &Value) -> R<Self> {
        array(v)?
            .iter()
            .enumerate()
            .map(|(i, x)| T::from_json(x).map_err(|e| format!("[{i}]: {e}")))
            .collect()
    }
}

impl<T: Json, const N: usize> Json for [T; N] {
    fn to_json(&self) -> Value {
        Value::Array(self.iter().map(Json::to_json).collect())
    }
    fn from_json(v: &Value) -> R<Self> {
        Vec::<T>::from_json(v)?
            .try_into()
            .map_err(|items: Vec<T>| format!("expected {N} items, got {}", items.len()))
    }
}

impl Json for QuotaRole {
    fn to_json(&self) -> Value {
        Value::String(
            match self {
                Self::Core => "core",
                Self::Leader => "leader",
                Self::Pow => "pow",
            }
            .into(),
        )
    }
    fn from_json(v: &Value) -> R<Self> {
        match v.as_str() {
            Some("core") => Ok(Self::Core),
            Some("leader") => Ok(Self::Leader),
            Some("pow") => Ok(Self::Pow),
            _ => Err(format!("{v} is not a role")),
        }
    }
}

impl<P: Json, W: Json, O: Json> Json for Case<P, W, O> {
    fn to_json(&self) -> Value {
        let mut m = Map::new();
        m.insert("public".into(), self.public.to_json());
        m.insert("witness".into(), self.witness.to_json());
        m.insert("outputs".into(), self.outputs.to_json());
        Value::Object(m)
    }
    fn from_json(v: &Value) -> R<Self> {
        let m = object(v, &["public", "witness", "outputs"])?;
        let get = |key: &str| field(m, key).map_err(|e| format!("{key}: {e}"));
        Ok(Self {
            public: P::from_json(get("public")?).map_err(|e| format!("public: {e}"))?,
            witness: W::from_json(get("witness")?).map_err(|e| format!("witness: {e}"))?,
            outputs: O::from_json(get("outputs")?).map_err(|e| format!("outputs: {e}"))?,
        })
    }
}

/// Encodes a field: by [`Json`], or as `elems` (a `Vec` of field elements)
/// or `hex` (a byte array).
macro_rules! enc {
    ($v:expr) => {
        Json::to_json($v)
    };
    ($v:expr, elems) => {
        elems_to_json($v)
    };
    ($v:expr, hex) => {
        hex_to_json($v)
    };
}

macro_rules! dec {
    ($v:expr) => {
        Json::from_json($v)
    };
    ($v:expr, elems) => {
        elems_from_json($v)
    };
    ($v:expr, hex) => {
        hex_from_json($v)
    };
}

/// `Json` for a struct generic over the field, every field listed (a
/// missing one does not compile), each with its key named after it.
macro_rules! json_struct {
    ($ty:ident { $($field:ident $(: $kind:ident)?),* $(,)? }) => {
        impl<F: PrimeField64> Json for $ty<F> {
            fn to_json(&self) -> Value {
                let mut m = Map::new();
                $( m.insert(stringify!($field).into(), enc!(&self.$field $(, $kind)?)); )*
                Value::Object(m)
            }
            fn from_json(v: &Value) -> R<Self> {
                let m = object(v, &[$(stringify!($field)),*])?;
                Ok(Self {
                    $( $field: field(m, stringify!($field))
                        .and_then(|x| dec!(x $(, $kind)?))
                        .map_err(|e| format!("{}: {e}", stringify!($field)))?, )*
                })
            }
        }
    };
}

impl<F: PrimeField64> Json for MerklePath<F> {
    fn to_json(&self) -> Value {
        let mut m = Map::new();
        m.insert("nodes".into(), self.nodes.to_json());
        m.insert("selectors".into(), self.selectors.to_json());
        Value::Object(m)
    }
    fn from_json(v: &Value) -> R<Self> {
        let m = object(v, &["nodes", "selectors"])?;
        Ok(Self {
            nodes: field(m, "nodes")
                .and_then(Json::from_json)
                .map_err(|e| format!("nodes: {e}"))?,
            selectors: field(m, "selectors")
                .and_then(Json::from_json)
                .map_err(|e| format!("selectors: {e}"))?,
        })
    }
}

json_struct!(PolPublic {
    slot,
    epoch_nonce,
    t0,
    t1,
    eligible_aged,
    eligible_latest,
    msg: hex,
    reward_value,
});
json_struct!(PolWitness {
    nf_key: elems,
    staking_sk: elems,
    value,
    nonce,
    set_selectors,
    cm_aged_path,
    nf_root_aged,
    set_aged_path,
    low_leaf_nf,
    low_leaf_next_nf,
    low_leaf_path,
    cm_root_latest,
    set_latest_path,
    reward_public_key,
    reward_randomness: elems,
});
json_struct!(PolOutputs {
    entropy_contribution,
    reward_commitment,
});
json_struct!(TransferPublic {
    inputs_active,
    outputs_active,
    tx_cm_root,
    msg: hex,
});
json_struct!(TransferInput {
    spending_sk: elems,
    stake_pk,
    nonce,
    value,
    path,
});
json_struct!(TransferOutput {
    pk,
    stake_pk,
    value
});
json_struct!(TransferWitness {
    inputs,
    outputs,
    nonce_randomness: elems,
});
json_struct!(TransferOutputs {
    nullifiers,
    commitments,
    excess_value,
});
json_struct!(PoqPublic {
    core_quota,
    leader_quota,
    pow_quota,
    core_root,
    k_part_one: hex,
    k_part_two: hex,
    pol_epoch_nonce,
    pol_t0,
    pol_t1,
    pol_window_first_slot,
    pol_window_last_slot,
    pol_eligible_aged,
    pow_blend_difficulty,
});
json_struct!(PoqPolBranch {
    pol_sl,
    nf_key: elems,
    staking_sk: elems,
    value,
    nonce,
    set_selectors,
    cm_aged_path,
    set_aged_path,
    low_leaf_nf,
    low_leaf_next_nf,
    low_leaf_path,
});
json_struct!(PoqWitness {
    role,
    index,
    core_sk: elems,
    core_path,
    pol,
    pow_nonce: elems,
});
