//! Inputs for counterexample search (docs/proposals/counterexample-search.md
//! §5): for each type, a [`Plan`] says how its values are made, and the
//! [`Inputs`] built from the plans enumerates them smallest first (§5.1
//! phase 1), draws random ones of a growing size (phase 2), and shrinks a
//! random counterexample (§5.5).
//!
//! Every value is a closed term made of constructors and numbers, except a
//! `Fin n` (`Fin.ofNatLt n i byComputing`) and a `Map` (`Map.fromList xs`), which are
//! built by the library's own functions, so a map's invariant holds by
//! construction (§5.3). A proof field (`(ok: lo <= hi)`, a `Char`'s
//! `valid`) is `byComputing` where its proposition computes, at the fields
//! made, to an equation whose sides are the same (or a conjunction of
//! such), and `byDecision` where it computes to something else (`A ∨ B`,
//! `name ≠ ""`) and an instance decides, at those fields, that it holds: a
//! value whose proof field doesn't hold is never made (§5.4).

mod narrow;

use std::cell::RefCell;
use std::rc::Rc;

use self::narrow::Pattern;
pub(super) use self::narrow::Stated;
use crate::Elaborator;
use crate::check::{Ctx, quote_internal};
use stitchwort_core::collections::HashMap;
use stitchwort_core::registry::Builtin;
use stitchwort_core::value::{apply, conv, eval, force, same_term};
use stitchwort_core::{BigUint, DataId, DefId, Ev, Icit, Name, ProofMark, Sort, Term, Value};

/// The largest total input size enumerated.
const MAX_SIZE: usize = 100;

/// The most data types one search makes inputs for.
const MAX_PLANS: usize = 64;

/// The largest `Vec` length enumerated (a `Vec a n` with a known `n`).
const MAX_VEC: usize = 64;

/// How deep a random value of a recursive type may nest.
const MAX_DEPTH: usize = 40;

/// The most values one random tuple of inputs may be built from (each
/// number, list, constructor and part of one counts); past it the draw
/// gives up. The size shared among a value's parts keeps a draw to about
/// its size in values, far below this, so this is only a backstop against
/// values that grow faster than their size (SW-900).
const MAX_RANDOM_VALUES: usize = 1000;

/// How many times a random value with a proof field is drawn again when its
/// proof field doesn't hold.
const PROOF_RETRIES: usize = 16;

/// The characters enumerated, in order: a `Char`'s size is its position. The
/// line breaks are here so a statement about them (a parse's) can find one.
const ALPHABET: [char; 7] = ['a', 'b', '0', ' ', '\n', '\r', '\t'];

/// The `Float`s enumerated, by size: `0.0`, then `1.0` and `-1.0`, then
/// halves and twos.
const FLOAT_TIERS: [&[f64]; 3] = [&[0.0], &[1.0, -1.0], &[0.5, 2.0, -0.5, -2.0]];

/// The `Float`s a random one is often drawn from: signed zero, the NaN,
/// the infinities, the extremes.
const FLOAT_EDGES: [f64; 8] = [
    -0.0,
    f64::NAN,
    f64::INFINITY,
    f64::NEG_INFINITY,
    f64::MAX,
    f64::MIN_POSITIVE,
    0.1,
    1e300,
];

/// The most values of one size that a value of a type with patterns is shrunk to,
/// and how many sizes of them are tried.
const MAX_SMALLER: usize = 8;
const SMALLER_SIZES: usize = 4;

/// How many patterns ([`Inputs::patterned`]) have their first value at each
/// size, and how many values of one size each gives.
const PATTERNS_A_SIZE: usize = 8;
const MAX_FILLED: usize = 64;

/// The evaluation steps that making the values of one size may take for a type
/// with patterns, where making them blindly seldom gives one.
const BLIND_STEPS: u64 = 40_000;

/// The values of one type of one size.
type Tier = Rc<Vec<Term>>;

/// For some plans, whether those from the `.0`th on have values whose sizes
/// add up to `.1` ([`Inputs::sums_to`]), where it has been worked out.
type Sums = HashMap<(usize, usize), bool>;

/// How large an input is (SW-903).
#[derive(Clone, Copy, Debug, Default, PartialEq, Eq)]
pub struct Size {
    /// Its size as enumeration counts it: [`Inputs::enumerate`] makes it
    /// among the inputs of this total.
    pub total: usize,
    /// How many of its constructors have data fields (a list's length, a
    /// tree's nodes): its total without its numbers, characters and the
    /// like, whose magnitude can make an input large that is small in
    /// shape (a list of one large number).
    pub shape: usize,
}

impl Size {
    fn plus(self, other: Size) -> Size {
        Size {
            total: self.total.saturating_add(other.total),
            shape: self.shape.saturating_add(other.shape),
        }
    }
}

/// Two inputs, by their places among a search's: a value of `part` can be
/// part of a value of `whole` ([`Inputs::links`]).
#[derive(Clone, Copy, Debug, PartialEq, Eq)]
pub struct Link {
    part: usize,
    whole: usize,
}

/// One field of a constructor.
#[derive(Clone)]
enum Field {
    /// Data, made by a plan.
    Data(usize),
    /// A proof, of this type (in the context of the data type's parameters
    /// and the fields before it).
    Proof {
        prop: Term,
        /// Where `prop` doesn't compute to equations ([`Inputs::decidable`]): a
        /// function of the fields before it, 1 where it holds and 0 where it
        /// doesn't.
        decision: Option<Value>,
    },
}

/// How the values of one type are made.
enum Plan {
    /// Being worked out (a recursive type refers to itself).
    Pending,
    /// No inputs: some part of it has none.
    Failed,
    Nat,
    Int {
        int: DataId,
    },
    /// A `Char`: the alphabet, enumerated; any scalar value at random.
    Char {
        char_: DataId,
    },
    /// A `Float`, by its bits.
    Float {
        float: DataId,
    },
    /// `Fin n` for a known `n`: `Fin.ofNatLt n i byComputing`.
    Fin {
        of_nat_lt: DefId,
        n: BigUint,
    },
    /// `Vec a n` for a known `n`: `n` elements, by its constructors.
    Vec {
        vec: DataId,
        elem: usize,
        n: usize,
        /// Where `VCons`'s length, head and tail are among its fields.
        layout: [usize; 3],
        /// `Vec.fromList`, which shows a vector.
        from_list: Option<DefId>,
    },
    /// `Map k v`: `head` (`Map.fromList` at its type and ordering) applied
    /// to a list of pairs, made by plan `list`.
    Map {
        head: Term,
        list: usize,
    },
    /// A data type or record: for each constructor, its fields. A `List`
    /// also has its element's plan, so a random one is drawn by length.
    Data {
        data: DataId,
        args: Vec<Value>,
        ctors: Vec<Vec<Field>>,
        list: Option<usize>,
    },
}

/// A random number generator: SplitMix64, seeded from the statement, so a
/// search is repeatable (§5.1).
pub struct Rng(u64);

impl Rng {
    pub fn new(seed: u64) -> Rng {
        Rng(seed)
    }

    /// The seed for a statement: a hash of its text.
    pub fn seed_of(text: &str) -> u64 {
        // FNV-1a.
        text.bytes().fold(0xcbf2_9ce4_8422_2325, |h, b| {
            (h ^ u64::from(b)).wrapping_mul(0x0100_0000_01b3)
        })
    }

    pub fn next(&mut self) -> u64 {
        self.0 = self.0.wrapping_add(0x9e37_79b9_7f4a_7c15);
        let mut z = self.0;
        z = (z ^ (z >> 30)).wrapping_mul(0xbf58_476d_1ce4_e5b9);
        z = (z ^ (z >> 27)).wrapping_mul(0x94d0_49bb_1331_11eb);
        z ^ (z >> 31)
    }

    /// A number from 0 to `n` inclusive. For a place in a list, `n` is its
    /// length less one, so the caller has seen that the list isn't empty.
    pub fn upto(&mut self, n: usize) -> usize {
        (self.next() % (n as u64 + 1)) as usize
    }

    /// True one time in `n`.
    fn one_in(&mut self, n: u64) -> bool {
        self.next().is_multiple_of(n)
    }
}

fn number(n: impl Into<BigUint>) -> Term {
    Term::Nat(Rc::new(n.into()))
}

/// A closed term's number, if it is one.
fn nat_of(term: &Term) -> Option<&BigUint> {
    match term.strip_loc() {
        Term::Nat(n) => Some(n),
        _ => None,
    }
}

/// Makes the inputs of the types it's given plans for.
pub struct Inputs<'g> {
    e: &'g Elaborator,
    g: &'g Ev<'g>,
    plans: Vec<Plan>,
    /// By the type's identity ([`Inputs::identity`]): the printed form
    /// shortens names, so `Std.Nat` and a program's own `Nat` print alike,
    /// in `List Nat` too.
    keys: HashMap<String, usize>,
    tiers: RefCell<HashMap<(usize, usize), Tier>>,
    /// The most values of one type and size enumerated.
    tier_cap: usize,
    /// Numbers a random number is sometimes drawn from: the ones the
    /// program and the statement compare against, and one either side of
    /// each ([`Inputs::with_constants`]).
    constants: Vec<BigUint>,
    /// The texts written in the program and the statement, listed and drawn
    /// among the values of `text` ([`Inputs::with_texts`]).
    texts: Vec<Term>,
    /// Those that the program's own definitions write.
    beginnings: Vec<Term>,
    /// The plan of the library's `Text`.
    text: Option<usize>,
    /// The characters written in the program and the statement, listed after
    /// [`ALPHABET`] and drawn among the others ([`Inputs::with_chars`]).
    chars: Vec<char>,
    /// The data plans that a value has been made of, each with the different ones
    /// of its first: at most [`FEW_VALUES`], and only for a type with a proof in
    /// it.
    built: RefCell<HashMap<usize, Vec<Term>>>,
    /// For each plan whose values have been asked for, those that its proof
    /// fields were read for ([`Inputs::find_patterns`]): none where enough are
    /// made without.
    patterns: RefCell<HashMap<usize, Rc<Vec<Pattern>>>>,
    /// The parts of the statement that inputs are made for, where
    /// [`Inputs::falsify`] is to look for what it is false at.
    stated: &'g [Stated],
}

/// One random number in this many is one of the statement's constants,
/// where it has any; and one random text one of its texts.
const CONSTANT_ODDS: u64 = 3;

/// The most characters that a text of the program counts in its size. Listing
/// ends after eight sizes in a row without an input, so a type that only one
/// long text fits is still listed.
const TEXT_SIZE: usize = 8;

/// A search that found fewer different values than this of a type with a proof in
/// it says little, however many inputs it made of them.
const FEW_VALUES: usize = 20;

impl<'g> Inputs<'g> {
    pub fn new(e: &'g Elaborator, g: &'g Ev<'g>, tier_cap: usize) -> Self {
        Inputs {
            e,
            g,
            plans: Vec::new(),
            keys: HashMap::default(),
            tiers: RefCell::default(),
            tier_cap,
            constants: Vec::new(),
            texts: Vec::new(),
            beginnings: Vec::new(),
            text: None,
            chars: Vec::new(),
            built: RefCell::default(),
            patterns: RefCell::default(),
            stated: &[],
        }
    }

    /// These inputs, for a statement of the parts `stated`.
    pub(super) fn with_statement(mut self, stated: &'g [Stated]) -> Self {
        self.stated = stated;
        self
    }

    /// A plan for a type that none was made for: it has no values.
    pub(super) fn unplanned(&mut self) -> usize {
        self.plans.push(Plan::Failed);
        self.plans.len() - 1
    }

    /// These inputs, with `texts` among the values of `Text`: a `Currency`
    /// that is `"EUR"` or `"GBP"` has no others, and a program goes its own
    /// way for the texts it is written to look for.
    ///
    /// A text of a statement is also tried with each of `own` as its beginning
    /// ([`Inputs::falsify`]).
    pub fn with_texts(mut self, texts: &[String], own: &[String]) -> Self {
        let registry = self.g.env.registry();
        if let (Some((text, _)), Some(list), Some(char_)) = (
            registry.loaded_ctor(Builtin::MkText),
            registry.data(Builtin::List),
            registry.data(Builtin::Char),
        ) {
            let terms = |texts: &[String]| {
                (texts.iter())
                    .map(|t| {
                        let chars = t.chars().map(|c| char_term(char_, c)).collect();
                        Term::ctor(text, 0, vec![list_term(list, chars)])
                    })
                    .collect()
            };
            self.texts = terms(texts);
            self.beginnings = terms(own);
        }
        self
    }

    /// The size of `value`, if it is one of the program's texts: one for the
    /// text and one a character, whichever the characters are, so that they are
    /// listed among the short texts.
    fn size_of_written(&self, plan: usize, value: &Term) -> Option<usize> {
        if self.text != Some(plan) || !self.texts.iter().any(|t| same_term(t, value)) {
            return None;
        }
        let chars = match value.strip_loc() {
            Term::Ctor(_, _, fields) => fields.first().and_then(|chars| list_items(chars)),
            _ => None,
        };
        Some(1 + chars.map_or(0, |chars| chars.len().min(TEXT_SIZE)))
    }

    /// These inputs, with `constants` among the random numbers: a tariff's
    /// bands are at 1,000 and 20,000, far above any size a random number
    /// grows to, and the edges of its bands are where it goes wrong.
    pub fn with_constants(mut self, constants: Vec<BigUint>) -> Self {
        self.constants = constants;
        self
    }

    /// These inputs, with `chars` among the values of `Char`.
    pub fn with_chars(mut self, chars: &[char]) -> Self {
        let new = chars.iter().filter(|c| !ALPHABET.contains(c));
        self.chars = new.copied().collect();
        self
    }

    /// The characters listed, in order: each has its place as its size.
    fn listed_chars(&self) -> impl Iterator<Item = char> {
        ALPHABET.iter().chain(&self.chars).copied()
    }

    /// A random number ([`random_nat`]), or one of the constants. With no
    /// constants, the same draws as `random_nat` alone.
    fn random_number(&self, size: usize, top: bool, rng: &mut Rng) -> BigUint {
        if !self.constants.is_empty() && rng.one_in(CONSTANT_ODDS) {
            return self.constants[rng.upto(self.constants.len() - 1)].clone();
        }
        random_nat(size, top, rng)
    }

    /// The plan for closed type `ty`, if it has inputs.
    pub fn plan(&mut self, ty: &Value) -> Option<usize> {
        let g = self.g;
        let ty = force(g, ty.clone()).ok()?;
        let Value::Data(d, args) = &ty else {
            return None;
        };
        let key = self.identity(&ty)?;
        if let Some(&plan) = self.keys.get(&key) {
            return match self.plans[plan] {
                Plan::Failed => None,
                _ => Some(plan),
            };
        }
        if self.plans.len() >= MAX_PLANS {
            return None;
        }
        let at = self.plans.len();
        self.keys.insert(key, at);
        let core = |b: Builtin| g.env.registry().is_data(b, *d);
        let library = |b: Builtin| g.env.registry().loaded_data(b) == Some(*d);
        if core(Builtin::Nat) {
            self.plans.push(Plan::Nat);
            return Some(at);
        }
        self.plans.push(Plan::Pending);
        let plan = if core(Builtin::Int) {
            Some(Plan::Int { int: *d })
        } else if core(Builtin::Char) {
            Some(Plan::Char { char_: *d })
        } else if library(Builtin::Float) {
            Some(Plan::Float { float: *d })
        } else if library(Builtin::Fin) {
            self.fin_plan(args)
        } else if library(Builtin::Map) {
            self.map_plan(*d, args)
        } else if g.data(*d).path().to_string() == "Std.Vec" {
            self.vec_plan(*d, args)
        } else {
            self.data_plan(*d, args)
        };
        match plan {
            Some(plan) => {
                self.plans[at] = plan;
                if library(Builtin::Text) {
                    self.text = Some(at);
                }
                Some(at)
            }
            None => {
                self.plans[at] = Plan::Failed;
                None
            }
        }
    }

    /// A key that tells two types apart exactly: data types by their ids, all
    /// the way down their arguments, and any other argument (a number, an
    /// instance) by its term.
    ///
    /// A type can be nested as deeply as it computes to (`nest 5000`, a list
    /// of lists of …), so this walks it with a work list.
    fn identity(&self, v: &Value) -> Option<String> {
        let g = self.g;
        let mut key = String::new();
        // The arguments still to write, the next one last, and `None` for
        // the end of a data type's.
        let mut pending = vec![Some(v.clone())];
        while let Some(next) = pending.pop() {
            let Some(v) = next else {
                key.push(')');
                continue;
            };
            match force(g, v).ok()? {
                Value::Data(d, args) => {
                    key.push_str(&format!("D{}(", d.0));
                    pending.push(None);
                    pending.extend(args.iter().rev().cloned().map(Some));
                }
                Value::Nat(n) => key.push_str(&format!("N{n},")),
                other => key.push_str(&format!("{:?},", quote_internal(g, 0, &other).ok()?)),
            }
        }
        Some(key)
    }

    /// `Fin n`, `n` a number.
    fn fin_plan(&mut self, args: &[Value]) -> Option<Plan> {
        let g = self.g;
        let [n] = args else { return None };
        let Value::Nat(n) = force(g, n.clone()).ok()? else {
            return None;
        };
        let of_nat_lt = g.env.registry().loaded_def(Builtin::FinOfNatLt)?;
        Some(Plan::Fin {
            of_nat_lt,
            n: (*n).clone(),
        })
    }

    /// `Vec a n`, `n` a number, if its constructors are `VNil` and `VCons`
    /// with a length, a head and a tail.
    fn vec_plan(&mut self, d: DataId, args: &[Value]) -> Option<Plan> {
        let g = self.g;
        let data = g.data(d);
        let [a, n] = args else { return None };
        let Value::Nat(n) = force(g, n.clone()).ok()? else {
            return None;
        };
        let n = usize::try_from(n.as_ref()).ok().filter(|n| *n <= MAX_VEC)?;
        let [nil, cons] = data.ctors() else {
            return None;
        };
        if !nil.fields.is_empty() || cons.fields.len() != 3 {
            return None;
        }
        // The length is the field of type `Nat`; the tail the one of a type
        // of this data type; the head the other.
        let nat = g.env.registry().data(Builtin::Nat)?;
        let is = |t: &Term, f: &dyn Fn(&Term) -> bool| f(t.strip_loc());
        let length = cons.fields.iter().position(|(_, t)| {
            is(
                t,
                &|t| matches!(t, Term::Data(x, ps) if *x == nat && ps.is_empty()),
            )
        })?;
        let tail = cons
            .fields
            .iter()
            .position(|(_, t)| is(t, &|t| matches!(t, Term::Data(x, _) if *x == d)))?;
        let head = (0..3).find(|i| *i != length && *i != tail)?;
        let elem = self.plan(a)?;
        let from_list = self.declared("Std.Vec.fromList");
        Some(Plan::Vec {
            vec: d,
            elem,
            n,
            layout: [length, head, tail],
            from_list,
        })
    }

    /// `Map k v [ord]`: `Map.fromList` of a list of pairs.
    fn map_plan(&mut self, d: DataId, args: &[Value]) -> Option<Plan> {
        let g = self.g;
        let from_list = g.env.registry().loaded_def(Builtin::MapFromList)?;
        let list = g.env.registry().data(Builtin::List)?;
        let pair = g.env.registry().data(Builtin::Pair)?;
        let params = g.data(d).params();
        if params.len() != args.len() {
            return None;
        }
        // `Map.fromList`'s implicit arguments, by name: the map's
        // parameters.
        let mut head = Term::Def(from_list);
        let mut ty = force(g, g.def(from_list).ty_value().clone()).ok()?;
        let mut explicit = 0;
        while let Value::Pi(x, icit, _, cod, _) = ty.clone() {
            if icit == Icit::Explicit {
                explicit += 1;
                break;
            }
            let at = params.iter().position(|(p, _)| *p == x)?;
            head = Term::app_icit(head, quote_internal(g, 0, &args[at]).ok()?, icit);
            ty = force(g, cod.apply(g, args[at].clone()).ok()?).ok()?;
        }
        if explicit != 1 || args.len() < 2 {
            return None;
        }
        let pairs = Value::Data(
            list,
            vec![Value::Data(
                pair,
                vec![args[0].clone(), args[1].clone()].into(),
            )]
            .into(),
        );
        let list = self.plan(&pairs)?;
        Some(Plan::Map { head, list })
    }

    /// The plan for data type `d` applied to `args`.
    fn data_plan(&mut self, d: DataId, args: &[Value]) -> Option<Plan> {
        let g = self.g;
        let data = g.data(d);
        if !data.indices().is_empty()
            || data.sort() == Sort::Prop
            || args.len() != data.params().len()
        {
            return None;
        }
        let mut ctors = Vec::new();
        for ctor in data.ctors() {
            let mut env: Vec<Value> = args.to_vec();
            let mut fields = Vec::new();
            for (j, ((_, field_ty), (erased, sort))) in ctor
                .fields
                .iter()
                .zip(ctor.field_erased.iter().zip(&ctor.field_sorts))
                .enumerate()
            {
                if *erased {
                    // A proof field: one whose proposition computes to
                    // equations, or that is decided (§5.4). A type field: none.
                    if *sort != Sort::Prop {
                        return None;
                    }
                    let decision = match self.decidable(&env, field_ty) {
                        true => None,
                        false => Some(self.decision(d, args, &ctor.fields[..=j])?),
                    };
                    fields.push(Field::Proof {
                        prop: field_ty.clone(),
                        decision,
                    });
                } else {
                    // A field whose type depends on an earlier field.
                    if (0..j).any(|ix| field_ty.mentions(ix)) {
                        return None;
                    }
                    let field = eval(g, &env, field_ty).ok()?;
                    fields.push(Field::Data(self.plan(&field)?));
                }
                env.push(Value::var_unmarked(args.len() + j));
            }
            ctors.push(fields);
        }
        let list = if g.env.registry().is_data(Builtin::List, d) {
            match ctors.get(1).map(Vec::as_slice) {
                Some([Field::Data(elem), Field::Data(_)]) => Some(*elem),
                _ => None,
            }
        } else {
            None
        };
        Some(Plan::Data {
            data: d,
            args: args.to_vec(),
            ctors,
            list,
        })
    }

    /// Whether proposition `prop` (in `env`, the fields as variables) is
    /// one [`Inputs::proof`] can decide once they're known: an equation,
    /// or a conjunction of them.
    fn decidable(&self, env: &[Value], prop: &Term) -> bool {
        let g = self.g;
        let Ok(value) = eval(g, env, prop).and_then(|v| force(g, v)) else {
            return false;
        };
        self.decidable_value(&value, 0)
    }

    fn decidable_value(&self, value: &Value, depth: usize) -> bool {
        let g = self.g;
        match value {
            Value::Eq(..) => true,
            Value::Data(d, args) if depth < 8 && g.env.registry().is_data(Builtin::And, *d) => args
                .iter()
                .all(|a| force(g, a.clone()).is_ok_and(|a| self.decidable_value(&a, depth + 1))),
            Value::Data(d, _) => g.env.registry().is_data(Builtin::Unit, *d),
            _ => false,
        }
    }

    /// What decides the proposition that is the last of `fields`, those of a
    /// constructor of a data type at `args` up to a proof field
    /// ([`Field::Proof`]), if an instance does.
    fn decision(&self, d: DataId, args: &[Value], fields: &[(Name, Term)]) -> Option<Value> {
        let g = self.g;
        let (prop, before) = fields.split_last()?;
        let mut cx = Ctx::new(self.e, g.data(d).span());
        let mut env = args.to_vec();
        for (name, ty) in before {
            cx.bind(name, eval(g, &env, ty).ok()?);
            env.push(cx.last_var());
        }
        let prop = quote_internal(g, cx.level(), &eval(g, &env, &prop.1).ok()?).ok()?;
        let nat = Term::Data(g.env.registry().data(Builtin::Nat)?, Vec::new());
        let lam = |name: Name, body: Term| {
            Term::Lam(name, Icit::Explicit, Rc::new(body), ProofMark::Unknown)
        };
        let decided = crate::undo::attempt(&mut cx, |cx| {
            let decision = crate::bind::decide(cx, &prop)?.term(cx)?;
            let says = |n: u32| lam("_".into(), number(n));
            let decided = super::by_deciding(cx, prop.clone(), nat, decision, says(1), says(0))?;
            let decided =
                (before.iter().rev()).fold(decided, |body, (name, _)| lam(name.clone(), body));
            cx.e.finish(&decided, 0)
        });
        eval(g, &[], &decided.ok()??).ok()
    }

    /// Whether `decision` ([`Inputs::decision`]) says that its proposition holds
    /// at `fields`, the values of those before it.
    fn holds(&self, decision: &Value, fields: &[Value]) -> Option<bool> {
        let g = self.g;
        let mut said = decision.clone();
        for field in fields {
            said = apply(g, said, field.clone()).ok()?;
        }
        match force(g, said).ok()? {
            Value::Nat(n) => Some(*n == BigUint::from(1u32)),
            _ => None,
        }
    }

    /// A proof of `prop` (closed, a value), if it holds by computation: an
    /// equation whose sides are the same is `byComputing`, a conjunction the pair of
    /// its proofs.
    fn proof(&self, prop: Value, depth: usize) -> Option<Term> {
        let g = self.g;
        let prop = force(g, prop).ok()?;
        match prop {
            Value::Eq(_, a, b) => conv(g, 0, &a, &b).ok()?.then_some(Term::Refl),
            Value::Data(d, args) if depth < 8 && g.env.registry().is_data(Builtin::And, d) => {
                let parts = args
                    .into_iter()
                    .map(|a| self.proof(a, depth + 1))
                    .collect::<Option<Vec<Term>>>()?;
                Some(Term::ctor(d, 0, parts))
            }
            Value::Data(d, _) if g.env.registry().is_data(Builtin::Unit, d) => {
                Some(Term::ctor(d, 0, Vec::new()))
            }
            _ => None,
        }
    }

    /// A type that one of `plans` has in it and that no value was made of,
    /// as it is shown: for each value tried, a proof field didn't hold. Of
    /// several, one that isn't made of another.
    pub fn without_values(&self, plans: &[usize]) -> Option<String> {
        let built = self.built.borrow();
        let at = self.innermost(plans, &|p| self.has_proofs(p) && !built.contains_key(&p))?;
        self.shown_type(at)
    }

    /// A type with a proof field that one of `plans` has in it and that fewer than
    /// [`FEW_VALUES`] different values were made of, as it is shown, and how many.
    /// Of several, one that isn't made of another.
    pub fn with_few_values(&self, plans: &[usize]) -> Option<(String, usize)> {
        let built = self.built.borrow();
        let few = |p: usize| (built.get(&p)).is_some_and(|values| values.len() < FEW_VALUES);
        let at = self.innermost(plans, &few)?;
        Some((self.shown_type(at)?, built[&at].len()))
    }

    /// The first plan that one of `plans` has in it and that `is` is true of: one
    /// that no other such is part of, if there is one.
    fn innermost(&self, plans: &[usize], is: &dyn Fn(usize) -> bool) -> Option<usize> {
        let within = |plan: usize| {
            let mut seen = Vec::new();
            self.reaches(plan, &mut |p| {
                seen.push(p);
                false
            });
            seen
        };
        let found: Vec<usize> = (plans.iter())
            .flat_map(|p| within(*p))
            .filter(|p| is(*p))
            .collect();
        let innermost = |p: &usize| (within(*p).iter()).all(|inner| inner == p || !is(*inner));
        (found.iter().copied())
            .find(innermost)
            .or(found.first().copied())
    }

    /// The type of data plan `at`, as it is shown.
    fn shown_type(&self, at: usize) -> Option<String> {
        let Plan::Data { data, args, .. } = &self.plans[at] else {
            return None;
        };
        let cx = Ctx::new(self.e, self.g.data(*data).span());
        Some(cx.show(&Value::Data(*data, args.clone().into())))
    }

    /// Constructor `c` of data plan `plan` with data fields `parts`, its
    /// proof fields made: `None` if one doesn't hold.
    fn build(&self, plan: usize, c: usize, parts: Vec<Term>) -> Option<Term> {
        let value = self.build_value(plan, c, parts)?;
        if self.has_proofs(plan) {
            let mut built = self.built.borrow_mut();
            let values = built.entry(plan).or_default();
            if values.len() < FEW_VALUES && !values.iter().any(|v| same_term(v, &value)) {
                values.push(value.clone());
            }
        }
        Some(value)
    }

    /// Whether a constructor of plan `plan` has a proof among its fields.
    fn has_proofs(&self, plan: usize) -> bool {
        let proofs = |c: &Vec<Field>| c.iter().any(|f| matches!(f, Field::Proof { .. }));
        matches!(&self.plans[plan], Plan::Data { ctors, .. } if ctors.iter().any(proofs))
    }

    fn build_value(&self, plan: usize, c: usize, parts: Vec<Term>) -> Option<Term> {
        let Plan::Data {
            data, args, ctors, ..
        } = &self.plans[plan]
        else {
            return None;
        };
        let fields = &ctors[c];
        if fields.iter().all(|f| matches!(f, Field::Data(_))) {
            return Some(Term::ctor(*data, c, parts));
        }
        let g = self.g;
        let mut env: Vec<Value> = args.clone();
        let mut out = Vec::with_capacity(fields.len());
        let mut parts = parts.into_iter();
        for field in fields {
            match field {
                Field::Data(_) => {
                    let part = parts.next()?;
                    env.push(eval(g, &[], &part).ok()?);
                    out.push(part);
                }
                Field::Proof { prop, decision } => {
                    let proof = match decision {
                        None => self.proof(eval(g, &env, prop).ok()?, 0)?,
                        // Only ever a proof, which running doesn't look at.
                        Some(decision) => {
                            let holds = self.holds(decision, &env[args.len()..])?;
                            holds.then_some(Term::Refl)?
                        }
                    };
                    env.push(stitchwort_core::erase::erased());
                    out.push(proof);
                }
            }
        }
        Some(Term::ctor(*data, c, out))
    }

    /// The data fields' plans of constructor `c` of data plan `plan`.
    fn data_fields(&self, plan: usize, c: usize) -> Vec<usize> {
        match &self.plans[plan] {
            Plan::Data { ctors, .. } => ctors[c]
                .iter()
                .filter_map(|f| match f {
                    Field::Data(p) => Some(*p),
                    Field::Proof { .. } => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    // Enumeration (§5.1 phase 1).

    /// The values of plan `plan` of size `size`, at most the tier cap.
    ///
    /// Depth: one tier asks for those of its type's parts, each of a smaller
    /// size where the type is a data type, and patterns only for those of a type
    /// that isn't in itself: a few frames for each plan at each size.
    fn tier(&self, plan: usize, size: usize) -> Tier {
        if let Some(tier) = self.tiers.borrow().get(&(plan, size)) {
            return tier.clone();
        }
        // Made first: making the others can take all the steps there are.
        let patterned = self.patterned(plan, size);
        let mut values = self.blind_tier(plan, size);
        for value in patterned {
            if values.len() < self.tier_cap && !values.iter().any(|v| same_term(v, &value)) {
                values.push(value);
            }
        }
        let values = Rc::new(values);
        self.tiers.borrow_mut().insert((plan, size), values.clone());
        values
    }

    /// The patterns of plan `plan` ([`Inputs::find_patterns`]).
    fn patterns(&self, plan: usize) -> Rc<Vec<Pattern>> {
        if let Some(patterns) = self.patterns.borrow().get(&plan) {
            return patterns.clone();
        }
        let found = Rc::new(self.find_patterns(plan));
        self.patterns.borrow_mut().insert(plan, found.clone());
        found
    }

    /// The values of size `size` that the patterns of plan `plan` give: a pattern
    /// counts as a constructor whose fields are its holes, and each few of them
    /// as one larger than those before.
    fn patterned(&self, plan: usize, size: usize) -> Vec<Term> {
        let patterns = self.patterns(plan);
        if patterns.is_empty() {
            return Vec::new();
        }
        let mut values = Vec::new();
        // Listing starts at the least size there can be.
        let least = self.least_total(&[plan]);
        for (at, pattern) in patterns.iter().enumerate() {
            let Some(left) = size.checked_sub(least + at / PATTERNS_A_SIZE) else {
                break;
            };
            let (holes, mut sums) = (pattern.holes(), Sums::default());
            self.products(&holes, left, MAX_FILLED, &mut sums, &mut |parts| {
                values.extend(self.fill(plan, pattern, parts));
                true
            });
        }
        values
    }

    /// The values of plan `plan` of size `size` that are made before its proof
    /// fields are looked at, at most the tier cap.
    fn blind_tier(&self, plan: usize, size: usize) -> Vec<Term> {
        let cap = self.tier_cap;
        let budget = &self.g.machine.budget;
        let least_left = match self.patterns(plan).is_empty() {
            true => 0,
            false => budget.work_left().saturating_sub(BLIND_STEPS),
        };
        let values = match &self.plans[plan] {
            Plan::Pending | Plan::Failed => Vec::new(),
            Plan::Nat => vec![number(size)],
            // 0, 1, -1, 2, -2, …: `OfNat n` and `NegSucc (n - 1)`.
            Plan::Int { int } => {
                let mut values = vec![Term::ctor(*int, 0, vec![number(size)])];
                if size > 0 {
                    values.push(Term::ctor(*int, 1, vec![number(size - 1)]));
                }
                values
            }
            Plan::Char { char_ } => (self.listed_chars().nth(size))
                .map(|c| vec![char_term(*char_, c)])
                .unwrap_or_default(),
            Plan::Float { float } => FLOAT_TIERS
                .get(size)
                .map(|xs| xs.iter().map(|x| float_term(*float, *x)).collect())
                .unwrap_or_default(),
            Plan::Fin { of_nat_lt, n } => {
                if BigUint::from(size) < *n {
                    vec![fin_term(*of_nat_lt, n, BigUint::from(size))]
                } else {
                    Vec::new()
                }
            }
            Plan::Vec {
                vec,
                elem,
                n,
                layout,
                ..
            } => {
                let mut values = Vec::new();
                self.products(
                    &vec![*elem; *n],
                    size,
                    cap,
                    &mut Sums::default(),
                    &mut |parts| {
                        values.push(vec_term(*vec, *layout, parts));
                        values.len() < cap
                    },
                );
                values
            }
            Plan::Map { head, list } => self
                .tier(*list, size)
                .iter()
                .map(|xs| Term::app(head.clone(), xs.clone()))
                .collect(),
            Plan::Data { ctors, .. } => {
                let mut values = Vec::new();
                for c in 0..ctors.len() {
                    let fields = self.data_fields(plan, c);
                    if fields.is_empty() {
                        if size == 0
                            && let Some(v) = self.build(plan, c, Vec::new())
                        {
                            values.push(v);
                        }
                    } else if size > 0 {
                        self.products(&fields, size - 1, cap, &mut Sums::default(), &mut |parts| {
                            if let Some(v) = self.build(plan, c, parts) {
                                values.push(v);
                            }
                            values.len() < cap && budget.work_left() >= least_left
                        });
                    }
                    if values.len() >= cap {
                        break;
                    }
                }
                values
            }
        };
        match self.text == Some(plan) && !self.texts.is_empty() {
            true => {
                let mut values: Vec<Term> = (values.into_iter())
                    .filter(|v| self.size_of_written(plan, v).is_none_or(|own| own == size))
                    .collect();
                for text in &self.texts {
                    if self.size_of_written(plan, text) == Some(size)
                        && !values.iter().any(|v| same_term(v, text))
                    {
                        values.push(text.clone());
                    }
                }
                values
            }
            false => values,
        }
    }

    /// Calls `each` with every tuple of values of `plans` whose sizes add up
    /// to `total`, in order (the first plan's smallest first), until it says
    /// to stop or `limit` tuples have been made. Whether it stopped.
    ///
    /// Only the ways of splitting `total` that some tuple has are followed
    /// (`sums`, which is for these `plans`), so the time is in the tuples
    /// made: of sixty records with no value of size 0, the ways of sharing
    /// out a total under sixty are more than could ever be tried, and none
    /// of them gives a tuple.
    fn products(
        &self,
        plans: &[usize],
        total: usize,
        limit: usize,
        sums: &mut Sums,
        each: &mut dyn FnMut(Vec<Term>) -> bool,
    ) -> bool {
        let mut made = 0;
        let mut sizes = vec![0; plans.len()];
        let mut stop = false;
        let mut splits = |at: usize, size: usize, left: usize| {
            !self.tier(plans[at], size).is_empty() && self.sums_to(plans, at + 1, left, sums)
        };
        compositions(
            total,
            plans.len(),
            &mut sizes,
            0,
            &mut splits,
            &mut |sizes| {
                let tiers: Vec<Tier> = plans
                    .iter()
                    .zip(sizes)
                    .map(|(p, s)| self.tier(*p, *s))
                    .collect();
                if tiers.iter().any(|t| t.is_empty()) {
                    return true;
                }
                // Every combination, the last plan's value changing fastest.
                let mut at = vec![0; tiers.len()];
                loop {
                    let tuple = at.iter().zip(&tiers).map(|(i, t)| t[*i].clone()).collect();
                    made += 1;
                    if !each(tuple) || made >= limit {
                        stop = true;
                        return false;
                    }
                    let mut k = tiers.len();
                    loop {
                        if k == 0 {
                            return true;
                        }
                        k -= 1;
                        at[k] += 1;
                        if at[k] < tiers[k].len() {
                            break;
                        }
                        at[k] = 0;
                    }
                }
            },
        );
        stop
    }

    /// Whether some values of the plans from `from` on have sizes that add up
    /// to `left`. It makes no tier that following the splits in order
    /// wouldn't.
    ///
    /// Depth: one frame for each plan.
    fn sums_to(&self, plans: &[usize], from: usize, left: usize, known: &mut Sums) -> bool {
        let Some(plan) = plans.get(from) else {
            return left == 0;
        };
        if let Some(known) = known.get(&(from, left)) {
            return *known;
        }
        let sizes = if from + 1 == plans.len() {
            left..=left
        } else {
            0..=left
        };
        let found = sizes.into_iter().any(|size| {
            !self.tier(*plan, size).is_empty() && self.sums_to(plans, from + 1, left - size, known)
        });
        known.insert((from, left), found);
        found
    }

    /// A total size that no tuple of values of `plans` is under, from their
    /// constructors alone: a record of data is at least 1, whatever its
    /// proof fields allow. [`Inputs::enumerate`] starts here, so that its
    /// "nothing for some sizes in a row" isn't the empty sizes before the
    /// first value of many records.
    fn least_total(&self, plans: &[usize]) -> usize {
        // The least size known of each plan, lowered until nothing changes:
        // a recursive type's is that of its smallest base case.
        let mut least: Vec<Option<usize>> = vec![None; self.plans.len()];
        let sum = |least: &[Option<usize>], parts: &[usize]| {
            parts
                .iter()
                .try_fold(0usize, |total, p| Some(total.saturating_add(least[*p]?)))
        };
        loop {
            let mut changed = false;
            for (at, plan) in self.plans.iter().enumerate() {
                let size = match plan {
                    Plan::Pending | Plan::Failed => None,
                    Plan::Nat
                    | Plan::Int { .. }
                    | Plan::Char { .. }
                    | Plan::Float { .. }
                    | Plan::Fin { .. } => Some(0),
                    Plan::Vec { elem, n, .. } if *n > 0 => {
                        least[*elem].map(|size| size.saturating_mul(*n))
                    }
                    Plan::Vec { .. } => Some(0),
                    Plan::Map { list, .. } => least[*list],
                    Plan::Data { ctors, .. } => (0..ctors.len())
                        .filter_map(|c| match self.data_fields(at, c).as_slice() {
                            [] => Some(0),
                            fields => sum(&least, fields).map(|size| size.saturating_add(1)),
                        })
                        .min(),
                };
                if size != least[at] {
                    least[at] = size;
                    changed = true;
                }
            }
            if !changed {
                break;
            }
        }
        // A type with no finite value has none to enumerate at any size.
        sum(&least, plans).unwrap_or(0)
    }

    /// Up to `max` tuples of inputs for `plans`, smallest total size first;
    /// the largest total size reached; and whether they're all there are
    /// (finitely many: all `Bool`s, say).
    pub fn enumerate(&self, plans: &[usize], max: usize) -> (Vec<Vec<Term>>, usize, bool) {
        if plans.is_empty() {
            return (vec![Vec::new()], 0, true);
        }
        let mut out = Vec::new();
        let mut empty_sizes = 0;
        let mut largest = 0;
        let mut sums = Sums::default();
        for total in self.least_total(plans)..=MAX_SIZE {
            let before = out.len();
            let stopped = self.products(plans, total, max - out.len(), &mut sums, &mut |tuple| {
                out.push(tuple);
                out.len() < max
            });
            if out.len() > before {
                largest = total;
            }
            if stopped || out.len() >= max {
                return (out, largest, false);
            }
            empty_sizes = if out.len() == before {
                empty_sizes + 1
            } else {
                0
            };
            if empty_sizes > 8 {
                // Out of steps, sizes are empty that needn't be.
                let all = self.g.machine.budget.exhausted().is_none()
                    && !plans
                        .iter()
                        .any(|p| self.more_at_random(*p, out.is_empty()));
                return (out, largest, all);
            }
        }
        (out, largest, false)
    }

    // Random values (§5.1 phase 2).

    /// A random tuple of inputs for `plans`, each of size up to `size`, or
    /// `None` if it would take more than [`MAX_RANDOM_VALUES`] values.
    pub fn random_tuple(&self, plans: &[usize], size: usize, rng: &mut Rng) -> Option<Vec<Term>> {
        self.random_tuple_counted(plans, size, rng).0
    }

    /// [`Inputs::random_tuple`], and how many values it drew.
    fn random_tuple_counted(
        &self,
        plans: &[usize],
        size: usize,
        rng: &mut Rng,
    ) -> (Option<Vec<Term>>, usize) {
        let mut built = 0;
        let tuple = plans
            .iter()
            .map(|p| self.random(*p, size, rng, 0, &mut built))
            .collect();
        (tuple, built)
    }

    /// A random value of plan `plan` of size up to `size`: sometimes an edge
    /// value (a number past a machine word, a non-ASCII character, a NaN).
    /// `built` counts the values drawn so far for the tuple it's part of.
    fn random(
        &self,
        plan: usize,
        size: usize,
        rng: &mut Rng,
        depth: usize,
        built: &mut usize,
    ) -> Option<Term> {
        *built += 1;
        if depth > MAX_DEPTH || *built > MAX_RANDOM_VALUES {
            return None;
        }
        if self.text == Some(plan) && !self.texts.is_empty() && rng.one_in(CONSTANT_ODDS) {
            return Some(self.texts[rng.upto(self.texts.len() - 1)].clone());
        }
        match &self.plans[plan] {
            Plan::Pending | Plan::Failed => None,
            Plan::Nat => Some(number(self.random_number(size, depth == 0, rng))),
            Plan::Int { int } => {
                let magnitude = self.random_number(size, depth == 0, rng);
                Some(if rng.one_in(2) || magnitude == BigUint::from(0u32) {
                    Term::ctor(*int, 0, vec![number(magnitude)])
                } else {
                    Term::ctor(*int, 1, vec![number(magnitude - 1u32)])
                })
            }
            Plan::Char { char_ } => {
                let c = match !self.chars.is_empty() && rng.one_in(CONSTANT_ODDS) {
                    true => self.chars[rng.upto(self.chars.len() - 1)],
                    false => random_char(rng),
                };
                Some(char_term(*char_, c))
            }
            Plan::Float { float } => {
                let x = if rng.one_in(4) {
                    FLOAT_EDGES[rng.upto(FLOAT_EDGES.len() - 1)]
                } else {
                    let whole = rng.upto(2 * size) as f64 - size as f64;
                    whole / f64::from(1u32 << rng.upto(4))
                };
                Some(float_term(*float, x))
            }
            Plan::Fin { of_nat_lt, n } => {
                if *n == BigUint::from(0u32) {
                    return None;
                }
                let i = BigUint::from(rng.next()) % n;
                Some(fin_term(*of_nat_lt, n, i))
            }
            Plan::Vec {
                vec,
                elem,
                n,
                layout,
                ..
            } => {
                // The size shared evenly among the elements, as a list's is.
                let share = size / (*n).max(1);
                let parts = (0..*n)
                    .map(|_| self.random(*elem, share, rng, depth + 1, built))
                    .collect::<Option<Vec<Term>>>()?;
                Some(vec_term(*vec, *layout, parts))
            }
            Plan::Map { head, list } => Some(Term::app(
                head.clone(),
                self.random(*list, size, rng, depth + 1, built)?,
            )),
            Plan::Data {
                data, ctors, list, ..
            } => {
                // A list by its length, up to the size, as QuickCheck does,
                // with the size shared evenly among its elements, as
                // QuickCheck's generators of recursive types do: were each
                // element given all of it, a tree's children would each be
                // as large as the tree, and a value would grow faster than
                // exponentially in its size (SW-900). Evenly, not at random
                // as among a constructor's fields: each element is drawn up
                // to its share, so the elements vary anyway, a long list
                // keeps elements of size 1 rather than mostly 0, and no
                // more numbers are drawn.
                if let Some(elem) = list {
                    let length = rng.upto(size);
                    let share = size / length.max(1);
                    let items = (0..length)
                        .map(|_| self.random(*elem, share, rng, depth + 1, built))
                        .collect::<Option<Vec<Term>>>()?;
                    return Some(list_term(*data, items));
                }
                // A type with no constructors has no values.
                if ctors.is_empty() {
                    return None;
                }
                let patterns = self.patterns(plan);
                let few = !patterns.is_empty();
                if few && !rng.one_in(CONSTANT_ODDS) {
                    let pattern = &patterns[rng.upto(patterns.len() - 1)];
                    let holes = pattern.holes();
                    let share = size.saturating_sub(1) / holes.len().max(1);
                    let parts = (holes.iter())
                        .map(|hole| self.random(*hole, share, rng, depth + 1, built))
                        .collect::<Option<Vec<Term>>>()?;
                    return self.fill(plan, pattern, parts);
                }
                for _ in 0..if few { 1 } else { PROOF_RETRIES } {
                    // At size 0, a constructor without data fields where
                    // there is one.
                    let leaves: Vec<usize> = (0..ctors.len())
                        .filter(|c| self.data_fields(plan, *c).is_empty())
                        .collect();
                    let c = if size == 0 && !leaves.is_empty() {
                        leaves[rng.upto(leaves.len() - 1)]
                    } else {
                        rng.upto(ctors.len() - 1)
                    };
                    let fields = self.data_fields(plan, c);
                    // The size left, shared among the fields at random.
                    let weights: Vec<u64> = fields.iter().map(|_| rng.next() >> 40).collect();
                    let total: u64 = weights.iter().sum::<u64>().max(1);
                    let left = size.saturating_sub(1) as u64;
                    let parts = fields
                        .iter()
                        .zip(&weights)
                        .map(|(p, w)| {
                            let share = (left * w / total) as usize;
                            self.random(*p, share, rng, depth + 1, built)
                        })
                        .collect::<Option<Vec<Term>>>()?;
                    if let Some(value) = self.build(plan, c, parts) {
                        return Some(value);
                    }
                }
                None
            }
        }
    }

    // Parts of other inputs (SW-5245).

    /// Of `plans`, each two that one of `together` has both of, where a value
    /// of the first can be part of a value of the second: a `Claim` of a
    /// `List Claim`, a `Point` of a `Claim` that has a corner. `together` are
    /// the inputs that each hypothesis mentions.
    pub fn links(&self, plans: &[usize], together: &[Vec<usize>]) -> Vec<Link> {
        let mut links = Vec::new();
        for inputs in together {
            for &part in inputs {
                for &whole in inputs {
                    let link = Link { part, whole };
                    if part != whole
                        && !links.contains(&link)
                        && self.has_part(plans[whole], plans[part])
                    {
                        links.push(link);
                    }
                }
            }
        }
        links
    }

    /// Makes some of `input` parts of others, along `links`: each half the
    /// time, so that inputs with nothing in common are tried too. One that is
    /// a part already, or that another was taken from, stays as it is.
    /// Without links, no number is drawn.
    pub fn link(&self, plans: &[usize], links: &[Link], input: &mut [Term], rng: &mut Rng) {
        let mut settled = vec![false; input.len()];
        for &Link { part, whole } in links {
            if settled[part] || !rng.one_in(2) {
                continue;
            }
            let mut parts = self.within(plans[whole], &input[whole], plans[part]);
            if parts.is_empty() {
                continue;
            }
            input[part] = parts.swap_remove(rng.upto(parts.len() - 1));
            settled[part] = true;
            settled[whole] = true;
        }
    }

    /// `new`, a smaller input than `old`, with each input that was part of
    /// another in `old`, and whose place there changed, taken from that place
    /// again: `x` in `xs` gets smaller only together with `xs`. `None` if
    /// there is none.
    pub fn follow(
        &self,
        plans: &[usize],
        links: &[Link],
        old: &[Term],
        new: &[Term],
    ) -> Option<Vec<Term>> {
        let mut followed: Option<Vec<Term>> = None;
        for &Link { part, whole } in links {
            let now = followed.as_deref().unwrap_or(new);
            if same_term(&now[whole], &old[whole]) || !same_term(&now[part], &old[part]) {
                continue;
            }
            let before = self.within(plans[whole], &old[whole], plans[part]);
            let after = self.within(plans[whole], &now[whole], plans[part]);
            let among = |parts: &[Term], value: &Term| parts.iter().any(|p| same_term(p, value));
            if !among(&before, &old[part]) || among(&after, &old[part]) {
                continue;
            }
            if let Some(moved) = after.into_iter().find(|value| !among(&before, value)) {
                followed.get_or_insert_with(|| new.to_vec())[part] = moved;
            }
        }
        followed
    }

    /// The parts of plan `part` in `value` of plan `whole`, in order.
    fn within(&self, whole: usize, value: &Term, part: usize) -> Vec<Term> {
        let mut found = Vec::new();
        let mut pending = self.parts_of(whole, value);
        pending.reverse();
        while let Some((plan, value)) = pending.pop() {
            let inner = self.parts_of(plan, &value);
            if plan == part {
                found.push(value);
            }
            pending.extend(inner.into_iter().rev());
        }
        found
    }

    /// The parts that `value` of plan `plan` is made of, each with its plan. A
    /// list's are its elements, not the lists they begin.
    fn parts_of(&self, plan: usize, value: &Term) -> Vec<(usize, Term)> {
        let value = value.strip_loc();
        let all = |plan: usize, items: Vec<Term>| items.into_iter().map(|v| (plan, v)).collect();
        match &self.plans[plan] {
            Plan::Vec { elem, layout, .. } => all(*elem, vec_items(value, *layout)),
            Plan::Map { list, .. } => match value {
                Term::App(_, xs, _) => vec![(*list, (**xs).clone())],
                _ => Vec::new(),
            },
            Plan::Data {
                list: Some(elem), ..
            } => all(*elem, list_items(value).unwrap_or_default()),
            Plan::Data { ctors, .. } => match value {
                Term::Ctor(_, c, fields) => (ctors.get(*c).into_iter().flatten())
                    .zip(fields)
                    .filter_map(|(kind, field)| match kind {
                        Field::Data(plan) => Some((*plan, (**field).clone())),
                        Field::Proof { .. } => None,
                    })
                    .collect(),
                _ => Vec::new(),
            },
            _ => Vec::new(),
        }
    }

    /// Whether a value of plan `whole` can have a part of plan `part`
    /// ([`Inputs::within`]).
    fn has_part(&self, whole: usize, part: usize) -> bool {
        let mut seen = Vec::new();
        let mut pending = self.plans_within(whole);
        while let Some(plan) = pending.pop() {
            if plan == part {
                return true;
            }
            if !seen.contains(&plan) {
                seen.push(plan);
                pending.extend(self.plans_within(plan));
            }
        }
        false
    }

    /// The plans of [`Inputs::parts_of`]'s parts.
    fn plans_within(&self, plan: usize) -> Vec<usize> {
        match &self.plans[plan] {
            Plan::Vec { elem, .. } => vec![*elem],
            Plan::Map { list, .. } => vec![*list],
            Plan::Data {
                list: Some(elem), ..
            } => vec![*elem],
            Plan::Data { ctors, .. } => (ctors.iter().flatten())
                .filter_map(|field| match field {
                    Field::Data(plan) => Some(*plan),
                    Field::Proof { .. } => None,
                })
                .collect(),
            _ => Vec::new(),
        }
    }

    // Sizes (SW-903).

    /// The size of a tuple of inputs for `plans`: the sum of theirs.
    pub fn size_tuple(&self, plans: &[usize], input: &[Term]) -> Size {
        plans
            .iter()
            .zip(input)
            .fold(Size::default(), |total, (plan, value)| {
                total.plus(self.size(*plan, value))
            })
    }

    /// The size of input `value` of plan `plan`. Its total is as
    /// [`Inputs::tier`] counts it: a number its value (an `Int`'s
    /// `NegSucc n` `n + 1`), a `Char` or `Float` its tier (outside them, its
    /// code or magnitude), a `Fin` its number, a `Vec` or `Map` the sum of
    /// its elements', and a constructor 1 more than the sum of its data
    /// fields' (0 without any). Its shape counts only the constructors with
    /// data fields. Values drawn at random past a size (an edge number)
    /// count at their own size, saturating.
    fn size(&self, plan: usize, value: &Term) -> Size {
        let value = value.strip_loc();
        let atom = |total: usize| Size { total, shape: 0 };
        let nat = |n: &BigUint| usize::try_from(n).unwrap_or(usize::MAX);
        if let Some(size) = self.size_of_written(plan, value) {
            return Size {
                total: size,
                shape: size,
            };
        }
        match &self.plans[plan] {
            Plan::Pending | Plan::Failed => Size::default(),
            Plan::Nat => atom(nat_of(value).map_or(0, nat)),
            Plan::Int { .. } => atom(match value {
                Term::Ctor(_, c, fields) => fields
                    .first()
                    .and_then(|f| nat_of(f))
                    .map_or(0, |n| nat(n).saturating_add(*c)),
                _ => 0,
            }),
            Plan::Char { .. } => atom(char_code(value).map_or(0, |code| {
                (self.listed_chars().position(|c| c as u32 == code)).unwrap_or(code as usize)
            })),
            Plan::Float { .. } => atom(float_of(value).map_or(0, |x| {
                FLOAT_TIERS
                    .iter()
                    .position(|xs| xs.iter().any(|y| y.to_bits() == x.to_bits()))
                    .unwrap_or_else(|| {
                        if x.is_finite() {
                            // Saturates past `usize::MAX`.
                            x.abs().ceil() as usize
                        } else {
                            usize::MAX
                        }
                    })
            })),
            Plan::Fin { .. } => {
                let (_, args) = value.spine();
                atom(args.get(1).and_then(|i| nat_of(i)).map_or(0, nat))
            }
            Plan::Vec { elem, layout, .. } => vec_items(value, *layout)
                .iter()
                .fold(Size::default(), |total, item| {
                    total.plus(self.size(*elem, item))
                }),
            Plan::Map { list, .. } => match value {
                Term::App(_, xs, _) => self.size(*list, xs),
                _ => Size::default(),
            },
            Plan::Data { ctors, .. } => {
                let Term::Ctor(_, c, fields) = value else {
                    return Size::default();
                };
                let Some(kinds) = ctors.get(*c) else {
                    return Size::default();
                };
                let mut parts = kinds
                    .iter()
                    .zip(fields)
                    .filter_map(|(k, f)| match k {
                        Field::Data(p) => Some(self.size(*p, f)),
                        Field::Proof { .. } => None,
                    })
                    .peekable();
                if parts.peek().is_none() {
                    Size::default()
                } else {
                    parts.fold(Size { total: 1, shape: 1 }, Size::plus)
                }
            }
        }
    }

    // Shrinking (§5.5).

    /// Inputs like `input` but smaller in one place, the most promising
    /// first.
    pub fn shrink_tuple(&self, plans: &[usize], input: &[Term]) -> Vec<Vec<Term>> {
        let mut out = Vec::new();
        for (i, (plan, value)) in plans.iter().zip(input).enumerate() {
            for smaller in self.shrink(*plan, value) {
                let mut candidate = input.to_vec();
                candidate[i] = smaller;
                out.push(candidate);
            }
        }
        out
    }

    /// Values of plan `plan` smaller than `value`: subterms of the same
    /// type, numbers halved and decremented toward 0, list elements
    /// removed, and each part shrunk in place.
    fn shrink(&self, plan: usize, value: &Term) -> Vec<Term> {
        let value = value.strip_loc();
        match &self.plans[plan] {
            Plan::Pending | Plan::Failed => Vec::new(),
            Plan::Nat => nat_of(value)
                .map(shrink_nat)
                .unwrap_or_default()
                .into_iter()
                .map(number)
                .collect(),
            Plan::Int { int } => {
                let Term::Ctor(_, c, fields) = value else {
                    return Vec::new();
                };
                let Some(n) = fields.first().and_then(|f| nat_of(f)) else {
                    return Vec::new();
                };
                if *c == 0 {
                    shrink_nat(n)
                        .into_iter()
                        .map(|m| Term::ctor(*int, 0, vec![number(m)]))
                        .collect()
                } else {
                    // `-(n + 1)`: its negation first, then toward 0.
                    let mut out = vec![Term::ctor(*int, 0, vec![number(n + 1u32)])];
                    out.push(Term::ctor(*int, 0, vec![number(0u32)]));
                    out.extend(
                        shrink_nat(n)
                            .into_iter()
                            .map(|m| Term::ctor(*int, 1, vec![number(m)])),
                    );
                    out
                }
            }
            Plan::Char { char_ } => {
                let Some(code) = char_code(value) else {
                    return Vec::new();
                };
                // The alphabet's earlier characters; outside it, also
                // smaller codes, as numbers shrink.
                let at = ALPHABET.iter().position(|c| *c as u32 == code);
                let mut out: Vec<char> = ALPHABET[..at.unwrap_or(ALPHABET.len())].to_vec();
                if at.is_none() {
                    for smaller in shrink_nat(&BigUint::from(code)) {
                        if let Some(c) = u32::try_from(&smaller).ok().and_then(char::from_u32)
                            && !out.contains(&c)
                        {
                            out.push(c);
                        }
                    }
                }
                out.into_iter().map(|c| char_term(*char_, c)).collect()
            }
            Plan::Float { float } => {
                let Some(x) = float_of(value) else {
                    return Vec::new();
                };
                let mut out = Vec::new();
                for smaller in [0.0, 1.0, x.trunc(), x / 2.0] {
                    if smaller.to_bits() != x.to_bits()
                        && (smaller.abs() < x.abs() || !x.is_finite())
                        && !out.iter().any(|y: &f64| y.to_bits() == smaller.to_bits())
                    {
                        out.push(smaller);
                    }
                }
                out.into_iter().map(|y| float_term(*float, y)).collect()
            }
            Plan::Fin { of_nat_lt, n } => {
                let (_, args) = value.spine();
                let Some(i) = args.get(1).and_then(|a| nat_of(a)) else {
                    return Vec::new();
                };
                shrink_nat(i)
                    .into_iter()
                    .map(|j| fin_term(*of_nat_lt, n, j))
                    .collect()
            }
            Plan::Vec {
                vec, elem, layout, ..
            } => {
                let items = vec_items(value, *layout);
                let mut out = Vec::new();
                for (i, item) in items.iter().enumerate() {
                    for smaller in self.shrink(*elem, item) {
                        let mut parts = items.clone();
                        parts[i] = smaller;
                        out.push(vec_term(*vec, *layout, parts));
                    }
                }
                out
            }
            Plan::Map { head, list } => {
                let Term::App(_, xs, _) = value else {
                    return Vec::new();
                };
                self.shrink(*list, xs)
                    .into_iter()
                    .map(|ys| Term::app(head.clone(), ys))
                    .collect()
            }
            Plan::Data {
                data, list, ctors, ..
            } => {
                if let Some(elem) = list {
                    let Some(items) = list_items(value) else {
                        return Vec::new();
                    };
                    return shrink_list(&items, &|item| self.shrink(*elem, item))
                        .into_iter()
                        .map(|items| list_term(*data, items))
                        .collect();
                }
                let Term::Ctor(_, c, fields) = value else {
                    return Vec::new();
                };
                let Some(kinds) = ctors.get(*c) else {
                    return Vec::new();
                };
                let parts: Vec<(usize, Term)> = kinds
                    .iter()
                    .zip(fields)
                    .filter_map(|(k, f)| match k {
                        Field::Data(p) => Some((*p, (**f).clone())),
                        Field::Proof { .. } => None,
                    })
                    .collect();
                let mut out = Vec::new();
                // Where few values fit, `value` with a smaller part is seldom
                // one, so the smaller ones listed are tried too.
                if !self.patterns(plan).is_empty() {
                    let own = self.size(plan, value).total;
                    let least = self.least_total(&[plan]);
                    for size in least..least + SMALLER_SIZES {
                        let tier = self.tier(plan, size);
                        let smaller = tier.iter().filter(|v| self.size(plan, v).total < own);
                        out.extend(smaller.take(MAX_SMALLER).cloned());
                    }
                }
                // A part of the same type.
                for (p, part) in &parts {
                    if *p == plan {
                        out.push(part.clone());
                    }
                }
                // Each part shrunk.
                for (i, (p, part)) in parts.iter().enumerate() {
                    for smaller in self.shrink(*p, part) {
                        let mut new: Vec<Term> = parts.iter().map(|(_, t)| t.clone()).collect();
                        new[i] = smaller;
                        if let Some(v) = self.build(plan, *c, new) {
                            out.push(v);
                        }
                    }
                }
                out
            }
        }
    }

    // Showing (§9.1).

    /// Input `value` of plan `plan` as it's shown: like the value, except a
    /// `Fin` is its number, a `Vec` is `Vec.fromList` of its elements and a
    /// `Set` is `Set.fromList` of its items.
    pub fn shown(&self, plan: usize, value: &Term) -> Term {
        match &self.plans[plan] {
            Plan::Fin { .. } => {
                let (_, args) = value.spine();
                args.get(1).map_or_else(|| value.clone(), |i| (*i).clone())
            }
            Plan::Vec {
                vec,
                elem,
                layout,
                from_list,
                ..
            } => {
                let items = vec_items(value, *layout)
                    .iter()
                    .map(|item| self.shown(*elem, item))
                    .collect();
                match (from_list, self.g.env.registry().data(Builtin::List)) {
                    (Some(from_list), Some(list)) => {
                        Term::app(Term::Def(*from_list), list_term(list, items))
                    }
                    _ => vec_term(*vec, *layout, items),
                }
            }
            Plan::Map { head, list } => match value.strip_loc() {
                Term::App(_, xs, _) => Term::app(head.clone(), self.shown(*list, xs)),
                _ => value.clone(),
            },
            Plan::Data { ctors, .. } => match value.strip_loc() {
                Term::Ctor(d, c, fields) => {
                    let Some(kinds) = ctors.get(*c) else {
                        return value.clone();
                    };
                    let decided = kinds.iter().any(|k| {
                        matches!(
                            k,
                            Field::Proof {
                                decision: Some(_),
                                ..
                            }
                        )
                    });
                    let by_decision = decided.then(|| self.declared("Std.byDecision")).flatten();
                    let fields = kinds
                        .iter()
                        .zip(fields)
                        .map(|(k, f)| match k {
                            Field::Data(p) => self.shown(*p, f),
                            Field::Proof { decision, .. } => match (decision, by_decision) {
                                (Some(_), Some(id)) => Term::Def(id),
                                _ => (**f).clone(),
                            },
                        })
                        .collect();
                    let whole = Term::ctor(*d, *c, fields);
                    self.set_from_list(*d, &whole).unwrap_or(whole)
                }
                _ => value.clone(),
            },
            _ => value.clone(),
        }
    }

    /// `{ items = Map.fromList [(a, ()), …] }`, a `Set` as [`Self::map_plan`]
    /// makes the map in it, as `Set.fromList [a, …]`.
    fn set_from_list(&self, d: DataId, set: &Term) -> Option<Term> {
        let registry = self.g.env.registry();
        if &**self.g.data(d).path() != "Std.Set" {
            return None;
        }
        let Term::Ctor(_, 0, fields) = set else {
            return None;
        };
        let Term::App(_, entries, _) = fields.first()?.strip_loc() else {
            return None;
        };
        let list = registry.data(Builtin::List)?;
        let mut items = Vec::new();
        let mut rest = entries.strip_loc();
        while let Term::Ctor(_, 1, parts) = rest {
            let Term::Ctor(_, 0, entry) = parts.first()?.strip_loc() else {
                return None;
            };
            items.push((**entry.first()?).clone());
            rest = parts.get(1)?.strip_loc();
        }
        let from_list = self.declared("Std.Set.fromList")?;
        Some(Term::app(Term::Def(from_list), list_term(list, items)))
    }

    /// The library's definition at `path`, if it is loaded.
    fn declared(&self, path: &str) -> Option<DefId> {
        let mut defs = self.g.env.defs().iter();
        defs.position(|def| def.path().to_string() == path)
            .map(DefId)
    }

    /// Whether plan `plan`'s values are shown as terms rather than values
    /// (a `Map`, a `Fin`, a `Vec`, a proof field, or something containing
    /// one): the value of `Map.fromList xs` is its tree, and a proof is
    /// erased in a value.
    pub fn shown_as_term(&self, plan: usize) -> bool {
        self.reaches(plan, &mut |p| match &self.plans[p] {
            Plan::Fin { .. } | Plan::Map { .. } | Plan::Vec { .. } => true,
            Plan::Data { ctors, .. } => ctors
                .iter()
                .flatten()
                .any(|f| matches!(f, Field::Proof { .. })),
            _ => false,
        })
    }

    /// Whether random inputs of plan `plan` can be ones enumeration never
    /// makes, even when it makes all it can (a non-ASCII `Char`, a NaN); with
    /// none made, or with numbers that the program names, a number too: `n ==
    /// 8080 || n == 443` holds for none of the sizes tried.
    fn more_at_random(&self, plan: usize, none_made: bool) -> bool {
        self.reaches(plan, &mut |p| match self.plans[p] {
            Plan::Char { .. } | Plan::Float { .. } => true,
            Plan::Nat | Plan::Int { .. } => none_made || !self.constants.is_empty(),
            // Its patterns needn't be all that fits.
            Plan::Data { .. } => (self.patterns.borrow().get(&p)).is_some_and(|p| !p.is_empty()),
            _ => false,
        })
    }

    /// Whether `test` holds for plan `plan` or one of its parts.
    fn reaches(&self, plan: usize, test: &mut dyn FnMut(usize) -> bool) -> bool {
        let mut seen = Vec::new();
        let mut pending = vec![plan];
        while let Some(plan) = pending.pop() {
            if seen.contains(&plan) {
                continue;
            }
            seen.push(plan);
            if test(plan) {
                return true;
            }
            match &self.plans[plan] {
                Plan::Vec { elem, .. } => pending.push(*elem),
                Plan::Map { list, .. } => pending.push(*list),
                Plan::Data { ctors, .. } => {
                    pending.extend(ctors.iter().flatten().filter_map(|f| match f {
                        Field::Data(p) => Some(*p),
                        Field::Proof { .. } => None,
                    }));
                }
                _ => {}
            }
        }
        false
    }
}

/// Random numbers range up to at least this, whatever the size they are
/// drawn at: the size shared among a list's elements leaves each a few, and
/// programs compare numbers with constants such as 9 or 12 (a level above
/// 9), which numbers that small never reach.
const NUMBER_FLOOR: usize = 16;

/// The largest of the half of random numbers kept small.
const SMALL_NUMBER: usize = 4;

/// A random number up to `size` (or [`NUMBER_FLOOR`]), or, one time in ten
/// (less often for one in a larger input), one at an edge of a
/// machine word (the fast runtime switches representation at 2^64,
/// `rt/src/value.rs`), or at 2^52 or 2^53 (`Float`'s normal range's ends).
fn random_nat(size: usize, top: bool, rng: &mut Rng) -> BigUint {
    // Rarer for a number inside a larger input, which has more of them:
    // one edge number (a count of rounds past 2^64, a cell far above any
    // threshold) is enough to make the whole input run out of steps or hit
    // the same branch. A number that is a parameter of its own stays at one
    // in ten.
    let edge_odds = if top { 10 } else { (5 * size as u64).max(10) };
    if rng.one_in(edge_odds) {
        let two = BigUint::from(2u32);
        let edges = [
            two.pow(32),
            two.pow(52),
            two.pow(52) + 1u32,
            two.pow(53) - 1u32,
            two.pow(53),
            two.pow(63),
            two.pow(64) - 1u32,
            two.pow(64),
            two.pow(64) + 1u32,
        ];
        return edges[rng.upto(edges.len() - 1)].clone();
    }
    // Half of them small, so that numbers drawn for places and indexes
    // (a position in a grid whose rows are a few cells long) land on what
    // another part of the input has.
    if rng.one_in(2) {
        return BigUint::from(rng.upto(size.min(SMALL_NUMBER)));
    }
    BigUint::from(rng.upto(size.max(NUMBER_FLOOR)))
}

/// Numbers smaller than `n`, smallest first: 0, then `n` less a half, a
/// quarter, an eighth, … of it, down to one less (QuickCheck's
/// `shrinkIntegral`), so shrinking toward a boundary takes about log² n
/// steps, not n.
fn shrink_nat(n: &BigUint) -> Vec<BigUint> {
    let zero = BigUint::from(0u32);
    if *n == zero {
        return Vec::new();
    }
    let mut out = vec![zero];
    let mut part: BigUint = n >> 1;
    while part > BigUint::from(0u32) {
        let smaller = n - &part;
        if !out.contains(&smaller) {
            out.push(smaller);
        }
        part >>= 1;
    }
    let less = n - 1u32;
    if !out.contains(&less) {
        out.push(less);
    }
    out
}

/// A random character: mostly from the alphabet, sometimes any printable
/// ASCII one, sometimes any scalar value, including ones outside the
/// Basic Multilingual Plane.
fn random_char(rng: &mut Rng) -> char {
    match rng.upto(9) {
        0..=5 => ALPHABET[rng.upto(ALPHABET.len() - 1)],
        6 | 7 => char::from(b' ' + rng.upto(94) as u8),
        8 => ['é', 'ß', 'λ', '中', '😀'][rng.upto(4)],
        _ => loop {
            if let Some(c) = char::from_u32((rng.next() % 0x11_0000) as u32) {
                break c;
            }
        },
    }
}

/// Lists smaller than `items`: empty, either half, one element removed,
/// one element shrunk.
fn shrink_list(items: &[Term], shrink: &dyn Fn(&Term) -> Vec<Term>) -> Vec<Vec<Term>> {
    let n = items.len();
    let mut out: Vec<Vec<Term>> = Vec::new();
    if n == 0 {
        return out;
    }
    out.push(Vec::new());
    if n > 2 {
        out.push(items[n / 2..].to_vec());
        out.push(items[..n / 2].to_vec());
    }
    if n > 1 {
        for i in 0..n {
            let mut fewer = items.to_vec();
            fewer.remove(i);
            out.push(fewer);
        }
    }
    for (i, item) in items.iter().enumerate() {
        for smaller in shrink(item) {
            let mut new = items.to_vec();
            new[i] = smaller;
            out.push(new);
        }
    }
    out
}

fn char_term(char_: DataId, c: char) -> Term {
    Term::ctor(char_, 0, vec![number(c as u32), Term::Refl])
}

fn char_code(term: &Term) -> Option<u32> {
    match term.strip_loc() {
        Term::Ctor(_, 0, fields) => u32::try_from(nat_of(fields.first()?)?).ok(),
        _ => None,
    }
}

/// A `Float` from its double, with the NaN canonical (D701).
fn float_term(float: DataId, x: f64) -> Term {
    let bits = if x.is_nan() {
        0x7FF8_0000_0000_0000
    } else {
        x.to_bits()
    };
    Term::ctor(float, 0, vec![number(bits), Term::Refl])
}

fn float_of(term: &Term) -> Option<f64> {
    match term.strip_loc() {
        Term::Ctor(_, 0, fields) => Some(f64::from_bits(
            u64::try_from(nat_of(fields.first()?)?).ok()?,
        )),
        _ => None,
    }
}

fn fin_term(of_nat_lt: DefId, n: &BigUint, i: BigUint) -> Term {
    Term::app(
        Term::app(
            Term::app(Term::Def(of_nat_lt), number(n.clone())),
            number(i),
        ),
        Term::Refl,
    )
}

/// The vector of `items`, its constructors' fields laid out as `layout`
/// says (length, head, tail).
fn vec_term(vec: DataId, layout: [usize; 3], items: Vec<Term>) -> Term {
    let [length, head, tail] = layout;
    items
        .into_iter()
        .rev()
        .enumerate()
        .fold(Term::ctor(vec, 0, Vec::new()), |rest, (k, item)| {
            let mut fields = vec![Term::Refl, Term::Refl, Term::Refl];
            fields[length] = number(k);
            fields[head] = item;
            fields[tail] = rest;
            Term::ctor(vec, 1, fields)
        })
}

fn vec_items(term: &Term, layout: [usize; 3]) -> Vec<Term> {
    let [_, head, tail] = layout;
    let mut items = Vec::new();
    let mut at = term.strip_loc();
    while let Term::Ctor(_, 1, fields) = at {
        items.push((*fields[head]).clone());
        at = fields[tail].strip_loc();
    }
    items
}

fn list_term(list: DataId, items: Vec<Term>) -> Term {
    items
        .into_iter()
        .rev()
        .fold(Term::ctor(list, 0, Vec::new()), |rest, item| {
            Term::ctor(list, 1, vec![item, rest])
        })
}

fn list_items(term: &Term) -> Option<Vec<Term>> {
    let mut items = Vec::new();
    let mut at = term.strip_loc();
    loop {
        match at {
            Term::Ctor(_, 0, _) => return Some(items),
            Term::Ctor(_, 1, fields) if fields.len() == 2 => {
                items.push((*fields[0]).clone());
                at = fields[1].strip_loc();
            }
            _ => return None,
        }
    }
}

/// Calls `each` with every way of writing `total` as `parts` sizes, in
/// order, until it says to stop. Whether it was told to stop. Part `i` is
/// given `size`, with `left` for the parts after it, only where
/// `splits(i, size, left)`.
fn compositions(
    total: usize,
    parts: usize,
    sizes: &mut Vec<usize>,
    from: usize,
    splits: &mut dyn FnMut(usize, usize, usize) -> bool,
    each: &mut dyn FnMut(&[usize]) -> bool,
) -> bool {
    if from + 1 >= parts {
        if parts == 0 {
            return total != 0 || each(sizes);
        }
        sizes[from] = total;
        return each(sizes);
    }
    for size in 0..=total {
        if !splits(from, size, total - size) {
            continue;
        }
        sizes[from] = size;
        if !compositions(total - size, parts, sizes, from + 1, splits, each) {
            return false;
        }
    }
    true
}

#[cfg(test)]
mod tests {
    use super::{BigUint, Rng, compositions, shrink_nat};

    fn all(total: usize, parts: usize) -> Vec<Vec<usize>> {
        let mut found = Vec::new();
        let mut sizes = vec![0; parts];
        compositions(total, parts, &mut sizes, 0, &mut |_, _, _| true, &mut |s| {
            found.push(s.to_vec());
            true
        });
        found
    }

    #[test]
    fn sizes_are_split_every_way_the_first_smallest_first() {
        assert_eq!(all(2, 2), [[0, 2], [1, 1], [2, 0]]);
        assert_eq!(all(1, 3), [[0, 0, 1], [0, 1, 0], [1, 0, 0]]);
        assert_eq!(all(3, 1), [[3]]);
        assert_eq!(all(0, 2), [[0, 0]]);
    }

    #[test]
    fn splitting_stops_when_told() {
        let mut seen = 0;
        let mut sizes = vec![0; 2];
        let finished = compositions(5, 2, &mut sizes, 0, &mut |_, _, _| true, &mut |_| {
            seen += 1;
            seen < 3
        });
        assert!(!finished);
        assert_eq!(seen, 3);
    }

    #[test]
    fn numbers_shrink_to_zero_then_closer_and_closer() {
        let n = |k: u32| BigUint::from(k);
        assert_eq!(
            shrink_nat(&n(100)),
            [n(0), n(50), n(75), n(88), n(94), n(97), n(99)]
        );
        assert_eq!(shrink_nat(&n(10)), [n(0), n(5), n(8), n(9)]);
        assert_eq!(shrink_nat(&n(1)), [n(0)]);
        assert_eq!(shrink_nat(&n(2)), [n(0), n(1)]);
        assert!(shrink_nat(&n(0)).is_empty());
    }

    /// SW-900: a random tuple of trees (types that hold a `List` of
    /// themselves) at the largest random size is drawn from a few values
    /// per unit of size, not from exponentially many: a list's elements
    /// share its size.
    #[test]
    fn random_trees_are_about_as_large_as_their_size() {
        std::thread::Builder::new()
            .stack_size(256 << 20)
            .spawn(random_trees)
            .expect("a thread")
            .join()
            .expect("the test passes");
    }

    fn random_trees() {
        use stitchwort_core::registry::Builtin;
        use stitchwort_core::{DataId, Value};
        use stitchwort_syntax::{SourceMap, parse_module};

        use super::{Inputs, MAX_RANDOM_VALUES};
        use crate::Elaborator;
        use crate::counterexample::RANDOM_SIZE;

        let mut sources = SourceMap::new();
        let core = sources.add("<prelude>", crate::prelude());
        let core = parse_module(core, crate::prelude()).expect("the core parses");
        let mut e = Elaborator::new();
        e.unit.loading_prelude = true;
        e.elaborate_module(&core);
        e.finish_core(crate::prelude()).expect("a complete core");
        let text = "type Rose: Type =\n  | Leaf\n  | Node (kids: List Rose)\n\n\
                    type Packet: Type =\n  | Number (value: Nat)\n  | Packets (items: List Packet)\n";
        let file = sources.add("trees", text);
        let module = parse_module(file, text).expect("parses");
        let errors = e.elaborate_module(&module);
        assert!(errors.is_empty(), "{errors:?}");
        let g = &e.ev();
        let data = |name: &str| {
            let at = g
                .env
                .datas()
                .iter()
                .position(|d| d.name().to_string() == name);
            Value::Data(DataId(at.expect("declared")), Vec::new().into())
        };
        let packet = data("Packet");
        let list = g.env.registry().data(Builtin::List).expect("List");
        let mut inputs = Inputs::new(&e, g, 1000);
        let plans: Vec<usize> = [
            data("Rose"),
            Value::Data(list, vec![packet.clone()].into()),
            packet,
        ]
        .iter()
        .map(|ty| inputs.plan(ty).expect("a plan"))
        .collect();
        let mut rng = Rng::new(Rng::seed_of("trees"));
        let mut most = 0;
        for _ in 0..500 {
            let (drawn, built) = inputs.random_tuple_counted(&plans, RANDOM_SIZE, &mut rng);
            assert!(drawn.is_some(), "a draw gave up after {built} values");
            most = most.max(built);
        }
        assert!(
            most <= 4 * plans.len() * RANDOM_SIZE,
            "a draw built {most} values"
        );
        assert!(most < MAX_RANDOM_VALUES);
    }

    #[test]
    fn the_same_seed_draws_the_same_numbers() {
        let mut a = Rng::new(Rng::seed_of("theorem"));
        let mut b = Rng::new(Rng::seed_of("theorem"));
        let drawn: Vec<usize> = (0..20).map(|_| a.upto(9)).collect();
        assert_eq!(drawn, (0..20).map(|_| b.upto(9)).collect::<Vec<_>>());
        assert!(drawn.iter().all(|k| *k <= 9));
        assert!(drawn.iter().any(|k| *k != drawn[0]));
    }
}
