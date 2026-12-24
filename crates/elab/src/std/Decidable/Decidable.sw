--| What `Decidable.holds` says about the decision, and [`DecEq.sound`].
-- These were in the core (docs/proposals/prelude-slim.md stage 3).

--| `x == y` says `x = y`.
theorem DecEq.sound ∀ [auto decEq: DecEq a] [x y: a] (h: (x == y) = True): x = y := (DecEq.decide x y).sound h

--| `x == y` is false only for different values.
theorem DecEq.soundFalse ∀ [auto eq: DecEq a] (x y: a) (h: (x == y) = False) (same: x = y): Void :=
  Bool.falseNotTrue (Eq.trans h.flipped ((DecEq.decide x y).complete same))

--| `x == x` is `True`, for any `DecEq` instance.
theorem DecEq.refl ∀ [auto eq: DecEq a] (x: a): (x == x) = True := (DecEq.decide x x).complete byComputing

--| `x != y` false says `x = y`.
theorem DecEq.neFalse ∀ [auto eq: DecEq a] (x y: a) (h: ((x != y): Bool) = False): x = y :=
  Decidable.notNotOf (DecEq.decide x y) (differ =>
    Bool.falseNotTrue (Eq.trans h.flipped ((Decidable.not (DecEq.decide x y)).complete differ)))

--| `x != y` true says they differ; the converse of [`DecEq.trueOfNe`].
theorem DecEq.neTrue ∀ [auto eq: DecEq a] [x y: a] (h: ((x != y): Bool) = True): x ≠ y := same =>
  Bool.falseNotTrue (rewrite Decidable.toBoolOfNot (Decidable.not (DecEq.decide x y)) (differ => differ same) at h)

--| `x ≠ y` says `x != y`; the converse of [`DecEq.neTrue`].
theorem DecEq.trueOfNe ∀ [auto eq: DecEq a] [x y: a] (h: x ≠ y): ((x != y): Bool) = True :=
  (Decidable.not (DecEq.decide x y)).complete h

--| `x ≠ y` says `x == y` is false; the converse of [`DecEq.soundFalse`].
theorem DecEq.falseOfNe ∀ [auto eq: DecEq a] [x y: a] (h: x ≠ y): (x == y) = False :=
  Decidable.toBoolOfNot (DecEq.decide x y) h

--| A nonzero factor on the right doesn't change `==`: cancelling, as a `Bool`.
-- It is here, not beside [`Nat.mulRightCancel`] in std/Nat/Arith.sw, because
-- it uses [`DecEq.refl`]: in Arith.sw it made every program that loads the
-- list toolkit load this file too.
theorem Nat.mulRightCancelBool ∀ [a b c: Nat] (nz: c ≠ 0): (a * c == b * c) = (a == b) :=
  if same: a = b then rewrite same, DecEq.refl (b * c), DecEq.refl b
  else rewrite DecEq.falseOfNe same, DecEq.falseOfNe (e => same (Nat.mulRightCancel a b c nz e))

--| A test of equality that fails, fails the other way round too.
theorem DecEq.falseFlipped ∀ [auto eq: DecEq a] (x y: a) (h: (x == y) = False): (y == x) = False := match e: y == x with
  | False => byComputing
  | True => (DecEq.soundFalse x y h (DecEq.sound e).flipped).impossible

--| A value is never `!=` to itself.
theorem DecEq.neSelf ∀ [auto eq: DecEq a] (x: a): ((x != x): Bool) = False := match e: ((x != x): Bool) with
  | True => (DecEq.neTrue e byComputing).impossible
  | False => byComputing

--| `x == y` is `y == x`.
theorem DecEq.eqComm ∀ [auto eq: DecEq a] (x y: a): (x == y) = (y == x) :=
  Bool.eqOf (x == y) (y == x) (h => rewrite DecEq.sound h then DecEq.refl y) (h =>
    rewrite DecEq.sound h then DecEq.refl x)

--| Proves a closed yes-or-no statement by running a checker for it. Write
--| `2 + 2 < 5 := byDecision`, or `Enter ∈ keys := byDecision`: Stitchwort finds
--| the checker for that kind of statement, runs it, and accepts the proof if the
--| answer is yes. Reach for it when the statement has no variables and its kind
--| is decidable (comparisons, membership, `∧`, `∨`, `¬`). It won't work when
--| the statement is false (`E-AUTO-FALSE`), when a variable blocks the checker
--| (`E-AUTO-STUCK`: split the variable with `cases`, or check every value with
--| [`Finite.check`]), or when the checking would take too long. To use a fact
--| already in scope or a short step from it (a side of a `∧`, `d ≠ 0` from
--| `0 < d`), write [`auto`] instead:
--| it is the same definition, named for that job.
--|
--| Details: a closed decidable statement, proved by deciding it. `auto` finds
--| its decision procedure, the elaborator runs it, and the proof is `d.sound
--| byComputing`, which the kernel checks by running `d`'s test again:
--| `theorem small: 2 + 2 < 5 := byDecision`, `theorem found: Enter ∈ keys :=
--| byDecision`.
-- (docs/proposals/decide.md §2, §6.2)
def byDecision [p: Prop] [auto h: p]: p := h

--| Gives whatever an `[auto]` parameter would be given, where a proof is
--| written out: a fact in scope, a check that can be run, or a short step from
--| the facts: a side of a `∧` fact, a goal `P ∧ Q` from `P` and `Q`, an
--| equation of pairs or records from their parts' equations, `d ≠ 0` from
--| `0 < d`, `1 ≤ d`, `2 ≤ d`, …,
--| a self-contradicting context, and, in a module that uses `arithmetic`, what
--| `arithmetic` proves from the facts. Without `arithmetic` it does no other
--| arithmetic: `0 < n` from `2 ≤ n` is `E-AUTO-STUCK`. Use it where a lemma's premise is an explicit parameter,
--| `Set.sizePopMin candidates candidate others auto`, or a record's proof
--| field, `{ first, isHead = auto }`, and write `(auto: xs.head = Some first)`
--| to say which fact is meant. When nothing is found, the error is the `[auto]`
--| parameter's (`E-AUTO-FALSE`, `E-AUTO-STUCK`, `E-AUTO-NONE`) with the
--| reason. `byDecision` is the same definition for a closed statement.
-- (docs/proposals/effectful-let-facts.md §4(c2), D4092)
def auto [p: Prop] [auto h: p]: p := h
