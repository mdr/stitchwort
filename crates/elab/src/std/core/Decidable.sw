--| `Decidable`, its combinators, the decisions for `Nat`
--| and `Bool`, and the uniqueness of equality proofs on `Bool`.
-- Loaded with the core: `==`, `if h: x = y` and `auto` run on `Decidable`, and
-- `deriving (DecEq)` writes `Decidable.yes` and `Nat.equal` in full
-- (docs/proposals/prelude-slim.md §2.1).

-- Decisions

--| A decision whether `p` holds: a test, `holds`, with proofs that it is
--| right both ways. `sound` turns `holds = True` into a proof of `p`, and
--| `complete` a proof of `p` into `holds = True`; [`Decidable.refute`] gets
--| `¬p` from `holds = False`. A `==`, a plain `if` and `&&` on a decidable
--| proposition are its `holds`, and an `if h: p` splits on it. The proofs are
--| erased, so at run time a decision is its `Bool`.
--|
--| Write an instance test first, `{ holds = Nat.leq m n, sound = …, complete =
--| … }`, so that `holds` computes to the test even on unknowns; `if h: … then
--| Decidable.yes … else Decidable.no …` gives the same answers, but its
--| `holds` is stuck on the `if`.
-- (docs/proposals/decidable-record.md)
type Decidable (p: Prop) = {
  holds: Bool,
  sound: holds = True → p,
  complete: p → holds = True
}

--| What a decision's `Bool` says when it is `False`: `p` is refuted. Splitting
--| on the test (`match h: x < y with | True => … | False => …`) and then
--| calling `d.sound` or this on its equation `h` is how a proof gets the
--| evidence for `p` or against it.
theorem Decidable.refute ∀ [p: Prop] (d: Decidable p) (e: d.holds = False): ¬p := h =>
  Bool.falseNotTrue (Eq.trans e.flipped (d.complete h))

--| A refutation of `p` gives `holds d = False`: the converse of
--| [`Decidable.refute`], which has no field of its own.
-- In the core: the reader writes it for a fact `d.holds = False` built from
-- `¬p` (docs/proposals/bool-as-proposition.md §5.4, step 2).
theorem Decidable.toBoolOfNot ∀ [p: Prop] (d: Decidable p) (n: ¬p): Decidable.holds d = False := match d with
  | { holds = True, sound = s, complete = c } => Void.impossible (n (s byComputing))
  | { holds = False, sound = s, complete = c } => byComputing

--| Double negation of a decided proposition: what `¬(n ≠ 3)` says about `n = 3`.
-- In the core: a guarded arm's equations use it for a `¬Q` condition, and
-- every guard counts it as a need, so in a library file it would load that
-- file into every program with a guard or a repeated name.
theorem Decidable.notNotOf ∀ [p: Prop] (d: Decidable p) (n: ¬¬p): p := match e: d.holds with
  | True => d.sound e
  | False => Void.impossible (n (Decidable.refute d e))

--| The decision that `p` holds, from a proof of it, for a decision whose
--| answer is known.
def Decidable.yes [p: Prop] (h: p): Decidable p := { holds = True, sound = e => h, complete = x => byComputing }

--| The decision that `p` is false, from a refutation of it: [`Decidable.yes`]'s
--| partner.
def Decidable.no [p: Prop] (r: ¬p): Decidable p :=
  { holds = False, sound = e => (Bool.falseNotTrue e).impossible, complete = h => (r h).impossible }

--| A decision of `q` from one of `p`, where each implies the other: the same
--| test, so `==` on a wrapper computes to `==` on what it wraps.
def Decidable.map [p q: Prop] (d: Decidable p) (forward: p → q) (backward: q → p): Decidable q :=
  { holds = d.holds, sound = h => forward (d.sound h), complete = x => d.complete (backward x) }

--| `ifYes` of the proof if the decision holds, `ifNo` of the refutation if not:
--| what `if h: p then a else b` means.
def Decidable.elim [p: Prop] [a: Type] (d: Decidable p) (ifYes: p → a) (ifNo: ¬p → a): a := match e: d.holds with
  | True => ifYes (d.sound e)
  | False => ifNo (Decidable.refute d e)

--| An `if` gives equal results when its branches do, whichever way it goes.
-- The proofs that `decreasing` generates (`f.unfold`) take a step through an
-- `if` with these (docs/proposals/well-founded-recursion.md §6.2).
theorem Decidable.elimCong ∀ [p: Prop] [a: Type] (d: Decidable p) (y1 y2: p → a) (n1 n2: ¬p → a)
    (sameYes: ∀ (h: p) => y1 h = y2 h)
    (sameNo: ∀ (r: ¬p) => n1 r = n2 r):
    Decidable.elim d y1 n1 = Decidable.elim d y2 n2 :=
  match d with
    | { holds = True, sound = s, complete = c } => sameYes (s byComputing)
    | { holds = False, sound = s, complete = c } => sameNo _

--| [`Decidable.elim`] for a proof: `if` with proofs as branches is this, and a
--| theorem with `decreasing (m1, m2)` makes its recursive calls through it.
-- (SW-1015)
-- (docs/proposals/well-founded-recursion.md, stage 3d)
theorem Decidable.elimProof ∀ [p a: Prop] (d: Decidable p) (ifYes: p → a) (ifNo: ¬p → a): a := match e: d.holds with
  | True => ifYes (d.sound e)
  | False => ifNo (Decidable.refute d e)

--| An `if` equals `z` when both its branches do.
-- What `decreasing (m1, m2)` generates proves `f.unfold` with it
-- (docs/proposals/well-founded-recursion.md, stage 3d).
theorem Decidable.elimEq ∀ [p: Prop] [a: Type] (d: Decidable p) (y: p → a) (n: ¬p → a) (z: a)
    (yesEq: ∀ (h: p) => y h = z)
    (noEq: ∀ (r: ¬p) => n r = z):
    Decidable.elim d y n = z :=
  match d with
    | { holds = True, sound = s, complete = c } => yesEq (s byComputing)
    | { holds = False, sound = s, complete = c } => noEq _

-- `if h: p then yes h else False` as `p && yes h`, and `if h: p then False
-- else no h` as `!p && no h`, with the branch given the proof the `if` gives
-- it: `arithmetic` reads and proves these `if`s with them.

--| `if h: p then yes h else False` holds only if the test does.
theorem Decidable.ifAndTest ∀ [p: Prop] (d: Decidable p) (yes: p → Bool)
    (h: Decidable.elim d yes (r => False) = True):
    d.holds = True :=
  match d with | { holds = True, sound = s, complete = c } => byComputing

--| `if h: p then yes h else False` holds only if its branch does, given the
--| proof of `p` from the test.
theorem Decidable.ifAndBranch ∀ [p: Prop] (d: Decidable p) (yes: p → Bool)
    (h: Decidable.elim d yes (r => False) = True):
    yes (d.sound (Decidable.ifAndTest d yes h)) = True :=
  match d with | { holds = True, sound = s, complete = c } => h

--| `if h: p then yes h else False` holds when the test and the branch do.
theorem Decidable.ifAndIntro ∀ [p: Prop] (d: Decidable p) (yes: p → Bool)
    (t: d.holds = True)
    (b: yes (d.sound t) = True):
    Decidable.elim d yes (r => False) = True :=
  match d with | { holds = True, sound = s, complete = c } => b

--| `if h: p then False else no h` holds only if the test is `False`.
theorem Decidable.ifNotAndTest ∀ [p: Prop] (d: Decidable p) (no: ¬p → Bool)
    (h: Decidable.elim d (x => False) no = True):
    d.holds = False :=
  match d with | { holds = False, sound = s, complete = c } => byComputing

--| `if h: p then False else no h` holds only if its branch does, given the
--| refutation of `p` from the test.
theorem Decidable.ifNotAndBranch ∀ [p: Prop] (d: Decidable p) (no: ¬p → Bool)
    (h: Decidable.elim d (x => False) no = True):
    no (Decidable.refute d (Decidable.ifNotAndTest d no h)) = True :=
  match d with | { holds = False, sound = s, complete = c } => h

--| `if h: p then False else no h` holds when the test is `False` and the
--| branch holds.
theorem Decidable.ifNotAndIntro ∀ [p: Prop] (d: Decidable p) (no: ¬p → Bool)
    (t: d.holds = False)
    (b: no (Decidable.refute d t) = True):
    Decidable.elim d (x => False) no = True :=
  match d with | { holds = False, sound = s, complete = c } => b

-- `if h: p then True else no h` as `p || no h`, where the branch uses the
-- refutation the `if` gives it: `arithmetic` reads its being `False` with
-- these.

--| `if h: p then True else no h` is `False` only if the test is.
theorem Decidable.ifOrFalseTest ∀ [p: Prop] (d: Decidable p) (no: ¬p → Bool)
    (h: Decidable.elim d (x => True) no = False):
    d.holds = False :=
  match d with | { holds = False, sound = s, complete = c } => byComputing

--| `if h: p then True else no h` is `False` only if its branch is, given
--| the refutation of `p` from the test.
theorem Decidable.ifOrFalseBranch ∀ [p: Prop] (d: Decidable p) (no: ¬p → Bool)
    (h: Decidable.elim d (x => True) no = False):
    no (Decidable.refute d (Decidable.ifOrFalseTest d no h)) = False :=
  match d with | { holds = False, sound = s, complete = c } => h

theorem Bool.ifThenElseCong ∀ [a: Type] (c: Bool) (t1 t2 e1 e2: Unit → a)
    (sameThen: ∀ (u: Unit) => t1 u = t2 u)
    (sameElse: ∀ (u: Unit) => e1 u = e2 u):
    Bool.ifThenElse c t1 e1 = Bool.ifThenElse c t2 e2 :=
  match c with
    | True => sameThen Trivial
    | False => sameElse Trivial

-- Decision procedures. `auto` and `if h: …` use those marked `instance`
-- (docs/proposals/interfaces.md §5.12); `=` is decided through `DecEq`
-- instead (below), and the procedures for `=` here are what its instances
-- are made of.

--| Decides whether a boolean is `True`: the test is the boolean itself.
def Bool.decTrue (b: Bool): Decidable (b = True) := { holds = b, sound = h => h, complete = h => h }

--| Decides whether two numbers are equal by [`Nat.equal`], which runs
--| natively on numbers however big.
def Nat.decEq (m n: Nat): Decidable (m = n) := {
  holds = Nat.equal m n,
  sound = h => Nat.equalSound m n h,
  complete = h => J (n' e => Nat.equal m n' = True) (Nat.equalRefl m) h
}

theorem Bool.trueNotFalse: True ≠ False
  | p => Bool.falseNotTrue p.flipped

--| Decides whether two booleans are equal.
def Bool.decEq: (a: Bool) → (b: Bool) → Decidable (a = b)
  | False, False => Decidable.yes byComputing
  | False, True => Decidable.no Bool.falseNotTrue
  | True, False => Decidable.no Bool.trueNotFalse
  | True, True => Decidable.yes byComputing

--| What [`Decidable.not`]'s test says when it is `True`.
theorem Decidable.notSound ∀ [p: Prop] (d: Decidable p) (h: Bool.not d.holds = True): ¬p := match d with
  | { holds = False, sound = s, complete = c } => x => Bool.falseNotTrue (c x)

--| What [`Decidable.not`]'s test says when `¬p` holds.
theorem Decidable.notComplete ∀ [p: Prop] (d: Decidable p) (r: ¬p): Bool.not d.holds = True := match d with
  | { holds = True, sound = s, complete = c } => Void.impossible (r (s byComputing))
  | { holds = False, sound = s, complete = c } => byComputing

--| `!p` is decided from a decision of `p`: its test is `not` of `p`'s.
instance Decidable.not [p: Prop] (d: Decidable p): Decidable (¬p) :=
  { holds = Bool.not d.holds, sound = Decidable.notSound d, complete = Decidable.notComplete d }

--| What [`Decidable.and`]'s test says when it is `True`.
theorem Decidable.andSound ∀ [p q: Prop] (dp: Decidable p) (dq: Decidable q)
    (h: Bool.ifThenElse dp.holds (u => dq.holds) (u => False) = True):
    p ∧ q :=
  match dp with | { holds = True, sound = s, complete = c } => Both (s byComputing) (dq.sound h)

--| What [`Decidable.and`]'s test says when `p ∧ q` holds.
theorem Decidable.andComplete ∀ [p q: Prop] (dp: Decidable p) (dq: Decidable q)
    (h: p ∧ q):
    Bool.ifThenElse dp.holds (u => dq.holds) (u => False) = True :=
  match dp with
    | { holds = True, sound = s, complete = c } => dq.complete h.right
    | { holds = False, sound = s, complete = c } => c h.left

--| A decision of `p && q` from decisions of each side, for two that are at
--| hand: its test is the `Bool` `&&` of theirs. Both are worked out before
--| this is called (an argument is); [`Decidable.andThen`], which conditions
--| use, decides `q` only once `p` holds.
def Decidable.and [p q: Prop] (dp: Decidable p) (dq: Decidable q): Decidable (p ∧ q) := {
  holds = Bool.ifThenElse dp.holds (u => dq.holds) (u => False),
  sound = Decidable.andSound dp dq,
  complete = Decidable.andComplete dp dq
}

--| What [`Decidable.andThen`]'s test says when it is `True`.
theorem Decidable.andThenSound ∀ [p q: Prop] (dp: Decidable p) (dq: Unit → Decidable q)
    (h: Bool.ifThenElse dp.holds (u => (dq Trivial).holds) (u => False) = True):
    p ∧ q :=
  match dp with | { holds = True, sound = s, complete = c } => Both (s byComputing) ((dq Trivial).sound h)

--| What [`Decidable.andThen`]'s test says when `p ∧ q` holds.
theorem Decidable.andThenComplete ∀ [p q: Prop] (dp: Decidable p) (dq: Unit → Decidable q)
    (h: p ∧ q):
    Bool.ifThenElse dp.holds (u => (dq Trivial).holds) (u => False) = True :=
  match dp with
    | { holds = True, sound = s, complete = c } => (dq Trivial).complete h.right
    | { holds = False, sound = s, complete = c } => c h.left

--| `p && q` is decided from a decision of `p`, and of `q` only once `p`
--| holds: `q`'s decision is passed unevaluated, and the test is the `Bool`
--| `&&`. So `if h: p && q` skips `q` when `p` is false, as `if p && q` does.
instance Decidable.andThen [p q: Prop] (dp: Decidable p) (dq: Unit → Decidable q): Decidable (p ∧ q) := {
  holds = Bool.ifThenElse dp.holds (u => (dq Trivial).holds) (u => False),
  sound = Decidable.andThenSound dp dq,
  complete = Decidable.andThenComplete dp dq
}

--| What [`Decidable.or`]'s test says when it is `True`.
theorem Decidable.orSound ∀ [p q: Prop] (dp: Decidable p) (dq: Decidable q)
    (h: Bool.ifThenElse dp.holds (u => True) (u => dq.holds) = True):
    p ∨ q :=
  match dp with
    | { holds = True, sound = s, complete = c } => Inl (s byComputing)
    | { holds = False, sound = s, complete = c } => Inr (dq.sound h)

--| What [`Decidable.or`]'s test says when `p ∨ q` holds.
theorem Decidable.orComplete ∀ [p q: Prop] (dp: Decidable p) (dq: Decidable q)
    (h: p ∨ q):
    Bool.ifThenElse dp.holds (u => True) (u => dq.holds) = True :=
  match dp, h with
    | { holds = True, sound = s, complete = c }, h => byComputing
    | { holds = False, sound = s, complete = c }, Inl a => Void.impossible (Bool.falseNotTrue (c a))
    | { holds = False, sound = s, complete = c }, Inr b => dq.complete b

--| A decision of `p || q` from decisions of each side, both worked out first,
--| as for [`Decidable.and`]: its test is the `Bool` `||` of theirs.
def Decidable.or [p q: Prop] (dp: Decidable p) (dq: Decidable q): Decidable (p ∨ q) := {
  holds = Bool.ifThenElse dp.holds (u => True) (u => dq.holds),
  sound = Decidable.orSound dp dq,
  complete = Decidable.orComplete dp dq
}

--| What [`Decidable.orElse`]'s test says when it is `True`.
theorem Decidable.orElseSound ∀ [p q: Prop] (dp: Decidable p) (dq: Unit → Decidable q)
    (h: Bool.ifThenElse dp.holds (u => True) (u => (dq Trivial).holds) = True):
    p ∨ q :=
  match dp with
    | { holds = True, sound = s, complete = c } => Inl (s byComputing)
    | { holds = False, sound = s, complete = c } => Inr ((dq Trivial).sound h)

--| What [`Decidable.orElse`]'s test says when `p ∨ q` holds.
theorem Decidable.orElseComplete ∀ [p q: Prop] (dp: Decidable p) (dq: Unit → Decidable q)
    (h: p ∨ q):
    Bool.ifThenElse dp.holds (u => True) (u => (dq Trivial).holds) = True :=
  match dp, h with
    | { holds = True, sound = s, complete = c }, h => byComputing
    | { holds = False, sound = s, complete = c }, Inl a => Void.impossible (Bool.falseNotTrue (c a))
    | { holds = False, sound = s, complete = c }, Inr b => (dq Trivial).complete b

--| `p || q` is decided from a decision of `p`, and of `q` only if `p` is
--| false, as [`Decidable.andThen`] decides `p && q`: the test is the `Bool`
--| `||`.
instance Decidable.orElse [p q: Prop] (dp: Decidable p) (dq: Unit → Decidable q): Decidable (p ∨ q) := {
  holds = Bool.ifThenElse dp.holds (u => True) (u => (dq Trivial).holds),
  sound = Decidable.orElseSound dp dq,
  complete = Decidable.orElseComplete dp dq
}

--| What [`Decidable.iff`]'s test says when it is `True`.
theorem Decidable.iffSound ∀ [p q: Prop] (dp: Decidable p) (dq: Decidable q)
    (h: Bool.ifThenElse dp.holds (u => dq.holds) (u => Bool.not dq.holds) = True):
    p ↔ q :=
  match dp with
    | { holds = True, sound = s, complete = c } => { forward = x => dq.sound h, backward = y => s byComputing }
    | { holds = False, sound = s, complete = c } => {
      forward = x => Void.impossible (Bool.falseNotTrue (c x)),
      backward = y => Void.impossible (Decidable.notSound dq h y)
    }

--| What [`Decidable.iff`]'s test says when `p ↔ q` holds.
theorem Decidable.iffComplete ∀ [p q: Prop] (dp: Decidable p) (dq: Decidable q)
    (h: p ↔ q):
    Bool.ifThenElse dp.holds (u => dq.holds) (u => Bool.not dq.holds) = True :=
  match dp with
    | { holds = True, sound = s, complete = c } => dq.complete (h.forward (s byComputing))
    | { holds = False, sound = s, complete = c } => Decidable.notComplete dq (y => Bool.falseNotTrue (c (h.backward y)))

--| `p ↔ q` is decided from decisions of each side, both always needed: its
--| test is whether their tests agree.
instance Decidable.iff [p q: Prop] (dp: Decidable p) (dq: Decidable q): Decidable (p ↔ q) := {
  holds = Bool.ifThenElse dp.holds (u => dq.holds) (u => Bool.not dq.holds),
  sound = Decidable.iffSound dp dq,
  complete = Decidable.iffComplete dp dq
}

--| What [`Decidable.dite`]'s test says when it is `True`.
theorem Decidable.diteSound ∀ [p: Prop] (d: Decidable p) (yes: p → Prop) (no: ¬p → Prop)
    (dyes: ∀ (h: p) => Decidable (yes h))
    (dno: ∀ (r: ¬p) => Decidable (no r))
    (h: Decidable.elim d (x => (dyes x).holds) (r => (dno r).holds) = True):
    Decidable.elim d yes no :=
  match d with
    | { holds = True, sound = s, complete = c } => (dyes (s byComputing)).sound h
    | { holds = False, sound = s, complete = c } => (dno _).sound h

--| What [`Decidable.dite`]'s test says when `if h: p then yes h else no h` holds.
theorem Decidable.diteComplete ∀ [p: Prop] (d: Decidable p) (yes: p → Prop) (no: ¬p → Prop)
    (dyes: ∀ (h: p) => Decidable (yes h))
    (dno: ∀ (r: ¬p) => Decidable (no r)) (h: Decidable.elim d yes no):
    Decidable.elim d (x => (dyes x).holds) (r => (dno r).holds) = True :=
  match d with
    | { holds = True, sound = s, complete = c } => (dyes (s byComputing)).complete h
    | { holds = False, sound = s, complete = c } => (dno _).complete h

--| `if h: p then yes h else no h` is decided from a decision of `p`, and of
--| `yes h` for every `h: p` and `no r` for every `r: ¬p`: its test is
--| `p`'s, then the matching branch's. An `if` whose branch uses the
--| condition's proof (`if i < xs.length then xs.getLt i = 0 else False`) is
--| `Decidable.elim d yes no`, so a proposition written that way is decided
--| by this, wherever a `Bool` is wanted; the search finds `dyes` and `dno`
--| by deciding each branch with its proof bound. An `if` whose branches
--| don't use the proof is the `Bool` test, and needs no instance.
instance Decidable.dite [p: Prop] (d: Decidable p) (yes: p → Prop) (no: ¬p → Prop)
    (dyes: ∀ (h: p) => Decidable (yes h))
    (dno: ∀ (r: ¬p) => Decidable (no r)):
    Decidable (Decidable.elim d yes no) :=
  {
    holds = Decidable.elim d (x => (dyes x).holds) (r => (dno r).holds),
    sound = Decidable.diteSound d yes no dyes dno,
    complete = Decidable.diteComplete d yes no dyes dno
  }

--| `m <= n` is decided by computing `Nat.leq m n`.
instance Nat.decLessEq (m: Nat) (n: Nat): Decidable (m ≤ n) :=
  { holds = Nat.leq m n, sound = h => h, complete = h => h }

--| `m < n` is decided by computing `Nat.leq (m + 1) n`.
instance Nat.decLessThan (m: Nat) (n: Nat): Decidable (m < n) :=
  { holds = Nat.leq (Succ m) n, sound = h => h, complete = h => h }

--| A proposition's proof, held as data: the wrapper [`Prop.irrel`] uses to
--| compare two proofs of one proposition. Constructing it ignores which proof
--| it is given, so two boxes of proofs of the same proposition are equal.
type Prop.Box (a: Prop): Type = | Mk (proof: a)

--| The proof held in a box.
def Prop.Box.unbox [a: Prop]: Prop.Box a → a
  | Prop.Box.Mk h => h

--| Any two proofs of the same proposition are equal (proof irrelevance): it
--| does not matter which proof of a fact you were given. The kernel treats
--| the proof inside [`Prop.Box.Mk`] as interchangeable, so the boxes are equal
--| by computation, and unboxing gives back the proofs.
theorem Prop.irrel ∀ (a: Prop) (p q: a): p = q :=
  J (y e => p = Prop.Box.unbox y) byComputing (byComputing: Prop.Box.Mk p = Prop.Box.Mk q)

--| Functions that take a proof of `p`, and agree on every proof, are equal:
--| [`Quot.funext`] for a domain that is a proposition. `decreasing` uses it
--| to follow a recursive call inside a continuation that takes a fact, such
--| as `Effect.bindAlwaysDv`'s.
-- `Quot.funext` needs a domain in `Type`, so apply it to the functions
-- precomposed with unboxing, then unbox again: `h => f (unbox (Mk h))`
-- computes to `f`.
theorem Prop.funextFrom ∀ (p: Prop) (b: p → Type) (f g: (h: p) → b h) (same: ∀ (h: p) => f h = g h): f = g :=
  let boxF: (k: Prop.Box p) → b (Prop.Box.unbox k) := match | Prop.Box.Mk h => f h
  let boxG: (k: Prop.Box p) → b (Prop.Box.unbox k) := match | Prop.Box.Mk h => g h
  let boxes: boxF = boxG :=
    Quot.funext (Prop.Box p) (k => b (Prop.Box.unbox k)) boxF boxG (match | Prop.Box.Mk h => same h)
  J (m e => f = (h => m (Prop.Box.Mk h))) byComputing boxes

--| Proofs of an equation in a type with decidable equality are unique. This
--| follows from [`Prop.irrel`] with no use of the decision.
theorem Decidable.uniqueEq ∀ (decide: (x: a) → (y: a) → Decidable (x = y)) (x y: a) (p q: x = y): p = q :=
  Prop.irrel (x = y) p q

--| Proofs that two booleans are equal are unique.
theorem Bool.uniqueEq ∀ (x y: Bool) (p q: x = y): p = q := Prop.irrel (x = y) p q

--| `Void` is decided: it is false. Membership in a list written out computes
--| to `y = x || … || Void`, decided one disjunct at a time, and this is the
--| last.
-- In the core, so `auto` never depends on what is loaded (D58).
instance Void.dec: Decidable Void :=
  { holds = False, sound = e => (Bool.falseNotTrue e).impossible, complete = .impossible }

--| `Unit` is decided: it is true. `List.Distinct` of a list written out
--| computes to `… ∧ Unit`, and this is the last.
instance Unit.dec: Decidable Unit := { holds = True, sound = e => Trivial, complete = u => byComputing }
