//! Closure environments, stored so that adding a variable copies at most
//! [`BLOCK`] values however many are in scope
//! (docs/proposals/persistent-environment.md).
//!
//! All the arithmetic that turns a variable's index or level into a place
//! in memory is in this module, and none of it is unsafe: a mistake here
//! reads the wrong variable the same way on every run, which the tests
//! against a plain `Vec` (below) would show.

#![forbid(unsafe_code)]

use super::{Value, drop_nested};
use std::rc::Rc;

/// The values in a full block, and the most a tail holds.
const BLOCK: usize = 32;
const SHIFT: u32 = BLOCK.trailing_zeros();
const _: () = assert!(BLOCK.is_power_of_two());

/// A full block: never changed once built, and shared by every environment
/// built on the one that filled it.
type Block = Rc<[Value; BLOCK]>;

/// One environment: the full blocks it stands on, then its own last values.
///
/// Unsized in `tail`, so that one allocation holds the spine's pointer and
/// the tail's values, and the pointer to it carries the tail's length. Only
/// ever built sized, as `Node<[Value; N]>` ([`sized`]), and then coerced.
///
/// Invariants, kept by every constructor ([`build`], [`Env::extend`],
/// [`Env::prefix`]) and relied on by the lookups:
///
/// - `spine` is `None` or holds at least one block, never `Some` of none;
/// - `tail` holds 1 to [`BLOCK`] values, or none only when the whole
///   environment is empty (so then `spine` is `None`);
/// - the variable at level `l` is `spine[l / BLOCK][l % BLOCK]` when that
///   block exists, and otherwise `tail[l - BLOCK * blocks]`.
///
/// So the innermost variable is always in the tail. Nothing reachable from
/// a node changes while a second holder could see it: the only writes are
/// the ones that take a node apart when its last holder frees it
/// ([`take_node`]).
#[derive(Debug)]
struct Node<T: ?Sized> {
    spine: Option<Rc<[Block]>>,
    /// Nothing, unless the `env-shadow` feature is on ([`shadow`]).
    shadow: Shadow,
    tail: T,
}

#[cfg(not(feature = "env-shadow"))]
use plain::*;
#[cfg(feature = "env-shadow")]
use shadow::*;

/// The `env-shadow` feature: every environment also carries its values as
/// one flat list, made from the flat list of the environment it was built
/// from and never from the blocks, and every variable read is compared
/// with the flat list's. For running real checks once over a change to
/// this module's arithmetic (docs/proposals/persistent-environment.md,
/// stage 2); it makes every extension copy the whole environment again,
/// and the reference-count tests below don't hold under it.
#[cfg(feature = "env-shadow")]
mod shadow {
    use crate::value::{Head, Value, Values};
    use std::rc::Rc;

    pub(super) type Shadow = Values;

    pub(super) fn shadow_of(values: impl FnOnce() -> Vec<Value>) -> Shadow {
        values().into()
    }

    pub(super) fn flat(shadow: &Shadow) -> &[Value] {
        shadow
    }

    /// Whether `a` and `b` are copies of one value: the same variable, or
    /// the same kind of value holding the same allocations.
    fn alike(a: &Value, b: &Value) -> bool {
        let same_spine = |s: &crate::value::Spine, t: &crate::value::Spine| match (&s.0, &t.0) {
            (None, None) => true,
            (Some(s), Some(t)) => Rc::ptr_eq(s, t),
            _ => false,
        };
        match (a, b) {
            (Value::Neutral(Head::Var(x, ..), s), Value::Neutral(Head::Var(y, ..), t)) => {
                x == y && same_spine(s, t)
            }
            (Value::Neutral(g, s), Value::Neutral(h, t)) => {
                std::mem::discriminant(g) == std::mem::discriminant(h) && same_spine(s, t)
            }
            (Value::Call(f, s, _), Value::Call(g, t, _)) => f == g && same_spine(s, t),
            (Value::Lam(_, _, c, _), Value::Lam(_, _, d, _))
            | (Value::Pi(_, _, _, c, _), Value::Pi(_, _, _, d, _)) => {
                c.env.ptr_eq(&d.env) && Rc::ptr_eq(&c.body, &d.body)
            }
            (Value::Ctor(d, c, fields), Value::Ctor(e, k, others)) => {
                d == e && c == k && Rc::ptr_eq(&fields.0, &others.0)
            }
            (Value::Nat(m), Value::Nat(n)) => m == n,
            _ => std::mem::discriminant(a) == std::mem::discriminant(b),
        }
    }

    pub(super) fn check_level(shadow: &Shadow, level: usize, found: &Value) {
        assert!(
            alike(&shadow[level], found),
            "level {level} of {}: the blocks hold {found:?}, the flat list {:?}",
            shadow.len(),
            shadow[level]
        );
    }

    pub(super) fn check_var(shadow: &Shadow, ix: usize, found: &Value) {
        check_level(shadow, shadow.len() - 1 - ix, found);
    }

    /// Reads every variable of a new environment both ways, each read
    /// checking itself.
    pub(super) fn check_all(env: &super::Env) {
        assert_eq!(env.len(), env.0.shadow.len());
        for level in 0..env.len() {
            env.level(level);
            env.var(env.len() - 1 - level);
        }
    }
}

#[cfg(not(feature = "env-shadow"))]
mod plain {
    use crate::value::Value;

    #[derive(Debug)]
    pub(super) struct Shadow;

    #[inline(always)]
    pub(super) fn shadow_of(_: impl FnOnce() -> Vec<Value>) -> Shadow {
        Shadow
    }

    pub(super) fn flat(_: &Shadow) -> &[Value] {
        &[]
    }

    #[inline(always)]
    pub(super) fn check_level(_: &Shadow, _: usize, _: &Value) {}

    #[inline(always)]
    pub(super) fn check_var(_: &Shadow, _: usize, _: &Value) {}

    #[inline(always)]
    pub(super) fn check_all(_: &super::Env) {}
}

/// A closure's environment: the values its body's variables stand for, the
/// innermost last. Separate from [`Values`](super::Values) (constructor
/// fields, which are built once and read by position): an environment grows
/// one variable at a time, from many shared starting points, so it is kept
/// as full blocks of 32 values, shared and never copied again, plus a tail
/// of at most 32 that an extension copies. Everything reaches the values
/// through the methods here, by de Bruijn index ([`Env::var`]) or by level
/// ([`Env::level`]).
///
/// Freeing one is bounded like freeing a [`Values`](super::Values).
#[derive(Clone)]
pub struct Env(Rc<Node<[Value]>>);

thread_local! {
    /// What a taken-apart environment is left holding, so taking it apart
    /// doesn't allocate.
    static EMPTY: Env = Env::empty();
}

/// A node of `N` tail values: the first of `old`, then `last` if `old` runs
/// out before `N`.
fn sized<const N: usize>(
    spine: Option<Rc<[Block]>>,
    old: &[Value],
    last: Option<Value>,
    shadow: Shadow,
) -> Rc<Node<[Value]>> {
    let mut last = last;
    let tail: [Value; N] = std::array::from_fn(|i| match old.get(i) {
        Some(value) => value.clone(),
        None => last.take().expect("a tail one longer than the values"),
    });
    Rc::new(Node {
        spine,
        shadow,
        tail,
    })
}

/// An environment whose tail is `old` followed by `last` (if any), 0 to
/// [`BLOCK`] values in all, on `spine`. The tail's length is only known at
/// run time, and a node can only be built with its length in its type,
/// hence one arm for each.
fn node(spine: Option<Rc<[Block]>>, old: &[Value], last: Option<Value>, shadow: Shadow) -> Env {
    macro_rules! of_length {
        ($($n:literal)*) => {
            match old.len() + usize::from(last.is_some()) {
                $($n => sized::<$n>(spine, old, last, shadow),)*
                n => panic!("an environment's tail of {n} values"),
            }
        };
    }
    let env = Env(
        of_length!(0 1 2 3 4 5 6 7 8 9 10 11 12 13 14 15 16 17 18 19 20 21 22 23 24 25 26 27 28
            29 30 31 32),
    );
    check_all(&env);
    env
}

fn block(values: &[Value]) -> Block {
    assert_eq!(values.len(), BLOCK);
    Rc::new(std::array::from_fn(|i| values[i].clone()))
}

/// How many full blocks an environment of `len` values stands on: as many
/// as leave a tail of 1 to [`BLOCK`].
fn blocks_under(len: usize) -> usize {
    len.saturating_sub(1) >> SHIFT
}

fn spine_of(blocks: impl ExactSizeIterator<Item = Block>) -> Option<Rc<[Block]>> {
    (blocks.len() > 0).then(|| blocks.collect())
}

/// A fresh environment of these values.
fn build(values: &[Value]) -> Env {
    let full = blocks_under(values.len()) * BLOCK;
    let (blocks, tail) = values.split_at(full);
    let blocks = blocks.as_chunks::<BLOCK>().0.iter();
    node(
        spine_of(blocks.map(|values| block(values))),
        tail,
        None,
        shadow_of(|| values.to_vec()),
    )
}

impl Env {
    /// No variables.
    pub fn empty() -> Env {
        node(None, &[], None, shadow_of(Vec::new))
    }

    fn blocks(&self) -> &[Block] {
        self.0.spine.as_deref().unwrap_or(&[])
    }

    pub fn len(&self) -> usize {
        self.blocks().len() * BLOCK + self.0.tail.len()
    }

    pub fn is_empty(&self) -> bool {
        self.0.tail.is_empty()
    }

    /// The variable with de Bruijn index `ix` (0 is the innermost). Panics
    /// if there is no such variable.
    #[inline]
    pub fn var(&self, ix: usize) -> &Value {
        let tail = &self.0.tail;
        let found = if ix < tail.len() {
            &tail[tail.len() - 1 - ix]
        } else {
            // Counting back from the end of the blocks. An index past the
            // outermost variable wraps to a level beyond every block, which
            // the spine's bounds check refuses.
            let blocks = self.blocks();
            let level = (blocks.len() * BLOCK).wrapping_sub(ix - tail.len() + 1);
            &blocks[level >> SHIFT][level & (BLOCK - 1)]
        };
        check_var(&self.0.shadow, ix, found);
        found
    }

    /// The variable bound at `level` (0 is the outermost). Panics if there
    /// is no such variable.
    pub fn level(&self, level: usize) -> &Value {
        let blocks = self.blocks();
        let found = match blocks.get(level >> SHIFT) {
            Some(block) => &block[level & (BLOCK - 1)],
            None => &self.0.tail[level - blocks.len() * BLOCK],
        };
        check_level(&self.0.shadow, level, found);
        found
    }

    /// The first `level` variables, as an environment of their own, sharing
    /// the blocks that lie wholly inside it. Panics if there are fewer.
    pub fn prefix(&self, level: usize) -> Env {
        assert!(level <= self.len(), "a prefix longer than the environment");
        let blocks = self.blocks();
        let kept = blocks_under(level);
        let rest = level - kept * BLOCK;
        let tail = match blocks.get(kept) {
            Some(block) => &block[..rest],
            None => &self.0.tail[..rest],
        };
        let spine = if kept == blocks.len() {
            self.0.spine.clone()
        } else {
            spine_of(blocks[..kept].iter().cloned())
        };
        let shadow = shadow_of(|| flat(&self.0.shadow)[..level].to_vec());
        node(spine, tail, None, shadow)
    }

    /// The variables, outermost first.
    pub fn iter(&self) -> impl DoubleEndedIterator<Item = &Value> + ExactSizeIterator {
        (0..self.len()).map(|level| self.level(level))
    }

    pub fn to_vec(&self) -> Vec<Value> {
        let mut values = Vec::with_capacity(self.len());
        for block in self.blocks() {
            values.extend_from_slice(&block[..]);
        }
        values.extend_from_slice(&self.0.tail);
        values
    }

    /// This environment with `value` added as the innermost variable;
    /// `self` is unchanged. Copies the tail (at most [`BLOCK`] values) and
    /// shares the blocks; one allocation, or three when the tail is full
    /// and becomes a block.
    pub fn extend(&self, value: Value) -> Env {
        let Node {
            spine,
            shadow,
            tail,
        } = &*self.0;
        let shadow = shadow_of(|| {
            let mut values = flat(shadow).to_vec();
            values.push(value.clone());
            values
        });
        if tail.len() < BLOCK {
            return node(spine.clone(), tail, Some(value), shadow);
        }
        let blocks = (self.blocks().iter().cloned())
            .chain(std::iter::once(block(tail)))
            .collect();
        node(Some(blocks), &[], Some(value), shadow)
    }

    /// The values [`Env::extend`] copies: the tail's.
    pub fn copied_by_extend(&self) -> usize {
        self.0.tail.len()
    }

    /// The same variables in an environment of its own: not [`Env::ptr_eq`]
    /// to this one, as one built afresh from the values wouldn't be, but
    /// sharing its blocks.
    pub fn unshared_copy(&self) -> Env {
        let shadow = shadow_of(|| flat(&self.0.shadow).to_vec());
        node(self.0.spine.clone(), &self.0.tail, None, shadow)
    }

    /// Whether another environment (or closure) holds these same variables.
    pub fn is_shared(&self) -> bool {
        Rc::strong_count(&self.0) > 1
    }

    /// How many environments and closures hold these same variables.
    #[cfg(test)]
    pub(super) fn holders(&self) -> usize {
        Rc::strong_count(&self.0)
    }

    /// Whether both are the same allocation, so certainly equal.
    pub fn ptr_eq(&self, other: &Env) -> bool {
        Rc::ptr_eq(&self.0, &other.0)
    }

    /// An address identifying the allocation, for keying by identity: two
    /// live environments with equal addresses are [`Env::ptr_eq`]. Valid only
    /// while the caller keeps the environment alive (a freed allocation's
    /// address can be reused); to compare two environments, use `ptr_eq`.
    pub fn address(&self) -> usize {
        Rc::as_ptr(&self.0).cast::<u8>() as usize
    }

    /// Moves the values onto `pending` if this is their last holder, and
    /// leaves `empty` in their place, for freeing them without recursing
    /// (see [`detach`](super::detach)).
    pub(super) fn take_apart(&mut self, empty: &Env, pending: &mut Vec<Value>) {
        take_node(std::mem::replace(&mut self.0, empty.0.clone()), pending);
    }

    /// The environment [`Env::take_apart`] leaves behind, unless the thread
    /// is ending.
    pub(super) fn placeholder() -> Option<Env> {
        EMPTY.try_with(Env::clone).ok()
    }
}

/// Moves the values of `node` onto `pending`: its tail's, and those of each
/// block that nothing else holds. Only if this is the last reference to the
/// node; otherwise just drops the reference.
fn take_node(mut node: Rc<Node<[Value]>>, pending: &mut Vec<Value>) {
    let mut take = |slots: &mut [Value]| {
        for slot in slots {
            pending.push(std::mem::replace(slot, Value::Refl));
        }
    };
    let Some(node) = Rc::get_mut(&mut node) else {
        return;
    };
    take(&mut node.tail);
    if let Some(blocks) = node.spine.as_mut().and_then(Rc::get_mut) {
        for block in blocks {
            if let Some(slots) = Rc::get_mut(block) {
                take(slots);
            }
        }
    }
}

impl Drop for Env {
    fn drop(&mut self) {
        if Rc::strong_count(&self.0) != 1 || self.0.tail.is_empty() {
            return;
        }
        let Ok(empty) = EMPTY.try_with(|empty| empty.0.clone()) else {
            return; // the thread is ending
        };
        drop_nested(std::mem::replace(&mut self.0, empty), take_node);
    }
}

impl std::fmt::Debug for Env {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        f.debug_tuple("Env")
            .field(&self.iter().collect::<Vec<_>>())
            .finish()
    }
}

impl From<Vec<Value>> for Env {
    fn from(values: Vec<Value>) -> Env {
        build(&values)
    }
}

impl From<&[Value]> for Env {
    fn from(values: &[Value]) -> Env {
        build(values)
    }
}

impl<const N: usize> From<[Value; N]> for Env {
    fn from(values: [Value; N]) -> Env {
        build(&values)
    }
}

impl FromIterator<Value> for Env {
    fn from_iter<I: IntoIterator<Item = Value>>(values: I) -> Env {
        build(&values.into_iter().collect::<Vec<_>>())
    }
}

#[cfg(target_pointer_width = "64")]
const _: () = assert!(std::mem::size_of::<Env>() == 16);

#[cfg(test)]
mod tests {
    use super::*;
    use crate::term::{Icit, Name, ProofMark, Sort, Term};
    use crate::value::{Closure, Head};
    use std::panic::{AssertUnwindSafe, catch_unwind};

    /// The values are variables, each known by its level.
    fn id(value: &Value) -> usize {
        match value {
            Value::Neutral(Head::Var(level, ..), _) => *level,
            other => panic!("not a variable: {other:?}"),
        }
    }

    fn values(ids: &[usize]) -> Vec<Value> {
        ids.iter().map(|&i| Value::var(i)).collect()
    }

    /// `env` holds exactly `model`, by every way of reading it, and is
    /// shaped as [`Node`] says.
    #[track_caller]
    fn agrees(env: &Env, model: &[usize]) {
        let n = model.len();
        assert_eq!(env.len(), n);
        assert_eq!(env.is_empty(), n == 0);
        for (level, &expected) in model.iter().enumerate() {
            assert_eq!(id(env.level(level)), expected, "level {level} of {n}");
            assert_eq!(id(env.var(n - 1 - level)), expected, "index of {level}");
        }
        assert_eq!(env.iter().len(), n);
        assert_eq!(env.iter().map(id).collect::<Vec<_>>(), model);
        let backwards: Vec<usize> = env.iter().rev().map(id).collect();
        assert!(backwards.iter().eq(model.iter().rev()));
        assert_eq!(env.to_vec().iter().map(id).collect::<Vec<_>>(), model);
        assert_eq!(env.copied_by_extend(), env.0.tail.len());

        let blocks = env.blocks().len();
        assert_eq!(blocks, blocks_under(n));
        assert_eq!(env.0.spine.is_some(), blocks > 0);
        assert_eq!(env.0.tail.len(), n - blocks * BLOCK);
        assert!(n == 0 || (1..=BLOCK).contains(&env.0.tail.len()));
    }

    fn panics(read: impl FnOnce()) -> bool {
        catch_unwind(AssertUnwindSafe(read)).is_err()
    }

    /// Every length up to 100, and each side of every block boundary up to
    /// 33 blocks.
    fn lengths() -> Vec<usize> {
        let mut lengths: Vec<usize> = (0..=100).collect();
        for boundary in (BLOCK..=33 * BLOCK).step_by(BLOCK) {
            lengths.extend([boundary - 1, boundary, boundary + 1]);
        }
        lengths.sort_unstable();
        lengths.dedup();
        lengths
    }

    /// One environment grown a variable at a time, every stage kept (so
    /// each shares its blocks with the later ones), against the list of
    /// levels it should hold: read every way, rebuilt from a list, cut to
    /// every prefix, and extended again from each prefix.
    #[test]
    fn every_length_agrees_with_a_plain_list() {
        const NEW: usize = 70_000;
        let longest = *lengths().last().unwrap();
        let model: Vec<usize> = (0..longest).collect();
        let mut stages = vec![Env::empty()];
        for level in 0..longest {
            stages.push(stages[level].extend(Value::var(level)));
        }
        for n in lengths() {
            let (env, model) = (&stages[n], &model[..n]);
            agrees(env, model);
            agrees(&Env::from(values(model)), model);
            agrees(&Env::from(&values(model)[..]), model);
            agrees(&values(model).into_iter().collect::<Env>(), model);
            let copy = env.unshared_copy();
            agrees(&copy, model);
            assert!(!copy.ptr_eq(env) && env.ptr_eq(&env.clone()));
            assert_ne!(env.address(), copy.address());

            let cuts: Vec<usize> = if n <= 100 {
                (0..=n).collect()
            } else {
                let near = |at: usize| at.saturating_sub(2)..=(at + 2).min(n);
                (near(0).chain(near(BLOCK)).chain(near(n / 2)))
                    .chain(near(n - BLOCK))
                    .chain(near(n))
                    .collect()
            };
            for cut in cuts {
                let prefix = env.prefix(cut);
                agrees(&prefix, &model[..cut]);
                let mut longer = model[..cut].to_vec();
                let mut grown = prefix;
                for step in 0..3 {
                    longer.push(NEW + step);
                    grown = grown.extend(Value::var(NEW + step));
                    agrees(&grown, &longer);
                }
            }
            // A sibling of the next stage, which leaves both as they were.
            let mut other = model.to_vec();
            other.push(NEW);
            agrees(&env.extend(Value::var(NEW)), &other);
            agrees(env, model);
        }
    }

    fn model_to(n: usize) -> Vec<usize> {
        (0..n).collect()
    }

    /// A variable that isn't there is refused, never read from a
    /// neighbouring block.
    #[test]
    fn reading_past_either_end_panics() {
        for n in [0, 1, 2, 31, 32, 33, 63, 64, 65, 100, 320, 321] {
            let env = Env::from(values(&model_to(n)));
            for beyond in [0, 1, 2, 30, 31, 32, 33, 63, 64, 65, 1 << 40] {
                let past = n + beyond;
                assert!(panics(|| _ = env.var(past)), "var {past} of {n}");
                assert!(panics(|| _ = env.level(past)), "level {past} of {n}");
                assert!(panics(|| _ = env.prefix(past + 1)), "prefix {past}+1");
            }
            assert!(panics(|| _ = env.var(usize::MAX)));
            assert!(panics(|| _ = env.level(usize::MAX)));
            assert!(panics(|| _ = env.prefix(usize::MAX)));
        }
    }

    /// A small generator of repeatable pseudo-random numbers.
    struct Random(u64);

    impl Random {
        fn below(&mut self, bound: usize) -> usize {
            self.0 = (self.0)
                .wrapping_mul(6364136223846793005)
                .wrapping_add(1442695040888963407);
            ((self.0 >> 33) as usize) % bound
        }
    }

    /// Many environments built from one another in a random order
    /// (extended, cut, copied, rebuilt, dropped), each checked against its
    /// list when made and all of them again at the end: building or freeing
    /// one never disturbs another that shares its blocks.
    #[test]
    fn random_histories_agree_with_plain_lists() {
        for seed in 0..4 {
            let mut random = Random(seed);
            let mut pool: Vec<(Env, Vec<usize>)> = vec![(Env::empty(), Vec::new())];
            let mut fresh = 0;
            for _ in 0..20_000 {
                let (env, model) = &pool[random.below(pool.len())];
                let mut model = model.clone();
                let made = match random.below(10) {
                    0..=5 if model.len() < 300 => {
                        fresh += 1;
                        model.push(fresh);
                        env.extend(Value::var(fresh))
                    }
                    6 | 7 => {
                        model.truncate(random.below(model.len() + 1));
                        env.prefix(model.len())
                    }
                    8 => env.unshared_copy(),
                    _ => Env::from(values(&model)),
                };
                agrees(&made, &model);
                if pool.len() < 48 {
                    pool.push((made, model));
                } else {
                    let slot = random.below(pool.len());
                    pool[slot] = (made, model);
                }
            }
            for (env, model) in &pool {
                agrees(env, model);
            }
        }
    }

    /// A value that holds one reference to `body`, so the body's count says
    /// how many copies of the value are alive.
    fn holding(body: &Rc<Term>) -> Value {
        closure_over(Env::empty(), body)
    }

    fn closure_over(env: Env, body: &Rc<Term>) -> Value {
        Value::Lam(
            Name::from("x"),
            Icit::Explicit,
            Closure {
                env,
                body: body.clone(),
            },
            ProofMark::Unknown,
        )
    }

    fn bodies(n: usize) -> Vec<Rc<Term>> {
        (0..n).map(|_| Rc::new(Term::Sort(Sort::Type(0)))).collect()
    }

    fn counts(bodies: &[Rc<Term>]) -> Vec<usize> {
        bodies.iter().map(Rc::strong_count).collect()
    }

    /// Extending copies the tail and shares the blocks: after 300
    /// extensions of a 200-value environment, a value in a block is still
    /// held once, and one in the tail once more for each extension. And
    /// every value is released exactly once, whatever the order the
    /// environments are freed in.
    #[test]
    fn blocks_are_shared_and_every_value_is_released_once() {
        let (bodies, extra) = (bodies(200), bodies(1));
        let env: Env = bodies.iter().map(holding).collect();
        let in_blocks = blocks_under(200) * BLOCK;
        assert_eq!(in_blocks, 192);
        assert!(counts(&bodies).iter().all(|&c| c == 2));

        let mut held: Vec<Env> = (0..300).map(|_| env.extend(holding(&extra[0]))).collect();
        assert!(counts(&bodies[..in_blocks]).iter().all(|&c| c == 2));
        assert!(counts(&bodies[in_blocks..]).iter().all(|&c| c == 302));
        assert_eq!(Rc::strong_count(&extra[0]), 301);
        for sibling in &held {
            let (ours, theirs) = (env.0.spine.as_ref(), sibling.0.spine.as_ref());
            assert!(Rc::ptr_eq(ours.unwrap(), theirs.unwrap()));
        }

        // More holders of every kind: longer (new blocks on the shared
        // ones), cut inside a block, at a boundary and in the tail, copied.
        let mut longer = held[0].clone();
        for _ in 0..100 {
            longer = longer.extend(holding(&extra[0]));
            held.push(longer.clone());
        }
        for cut in [0, 1, 31, 32, 33, 64, 100, 191, 192, 193, 200, 250, 301] {
            held.push(longer.prefix(cut));
            held.push(longer.prefix(cut).extend(holding(&extra[0])));
        }
        held.push(env.unshared_copy());
        held.push(env);
        held.push(longer);

        let mut random = Random(7);
        while !held.is_empty() {
            let at = random.below(held.len());
            drop(held.swap_remove(at));
        }
        assert!(counts(&bodies).iter().all(|&c| c == 1));
        assert_eq!(Rc::strong_count(&extra[0]), 1);
    }

    /// Environments nested in closures in environments, deeper than the
    /// recursive part of a drop goes, so most are freed through the work
    /// list ([`take_node`]): every value is still released exactly once,
    /// and a block that a second environment holds is left alone until
    /// that one goes too.
    #[test]
    fn nested_environments_release_every_value_once() {
        for sharers_first in [false, true] {
            let bodies = bodies(40);
            let mut sharers = Vec::new();
            let mut value = holding(&bodies[0]);
            for depth in 0..200 {
                // The nested value is in a block at even depths, in the
                // tail at odd ones.
                let mut inside: Vec<Value> = bodies.iter().map(holding).collect();
                inside[if depth % 2 == 0 { 3 } else { 39 }] = value;
                let env = Env::from(inside);
                if depth % 5 == 0 {
                    sharers.push(env.extend(holding(&bodies[1])));
                }
                value = closure_over(env, &bodies[2]);
            }
            assert!(counts(&bodies).iter().all(|&c| c >= 100));
            if sharers_first {
                drop(sharers);
                drop(value);
            } else {
                drop(value);
                // Each sharer still holds its block, and through it
                // everything nested below.
                assert!(counts(&bodies[4..32]).iter().all(|&c| c > 40));
                drop(sharers);
            }
            assert_eq!(counts(&bodies), vec![1; 40]);
        }
    }

    /// A chain of closures 30,000 deep, each held in the next one's
    /// environment (in its block or its tail, with or without a second
    /// holder of the block), frees on a stack far too small to recurse
    /// through it.
    #[test]
    fn freeing_deeply_nested_environments_does_not_overflow_the_stack() {
        for (place, shared) in [(0, false), (BLOCK, false), (0, true)] {
            std::thread::Builder::new()
                .stack_size(64 * 1024)
                .spawn(move || {
                    let body = Rc::new(Term::Sort(Sort::Type(0)));
                    let mut sharers = Vec::new();
                    let mut value = Value::Refl;
                    for _ in 0..30_000 {
                        let mut inside = vec![Value::Refl; BLOCK + 1];
                        inside[place] = value;
                        let env = Env::from(inside);
                        if shared {
                            sharers.push(env.extend(Value::Refl));
                        }
                        value = closure_over(env, &body);
                    }
                    drop(value);
                    drop(sharers);
                    assert_eq!(Rc::strong_count(&body), 1);
                })
                .unwrap()
                .join()
                .unwrap();
        }
    }

    /// The evaluator's extension of a 400-value environment copies its
    /// tail, not the 400; growing one from nothing to 400 copies at most a
    /// block for each.
    #[test]
    fn extending_a_long_environment_copies_only_its_tail() {
        crate::env_metrics::turn_on();
        let copied = crate::env_metrics::values_copied;
        let env = Env::from(values(&model_to(400)));
        let before = copied();
        let longer = crate::value::extend(&env, Value::var(400));
        assert_eq!(
            copied() - before,
            400 - blocks_under(400) as u64 * BLOCK as u64
        );
        agrees(&longer, &model_to(401));

        let before = copied();
        let mut env = Env::empty();
        for level in 0..400 {
            env = crate::value::extend(&env, Value::var(level));
        }
        // Tails of 0, then 1 to 32 over and over.
        let expected: u64 = (0..400u64)
            .map(|n| if n == 0 { 0 } else { (n - 1) % 32 + 1 })
            .sum();
        assert_eq!(copied() - before, expected);
        assert!(expected < 400 * 17);
    }
}
