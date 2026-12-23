# Named conditions whose right side needs the left (SW-7690)

**Status:** proposal, 23 December 2026. Paper lane: no compiler change, no
build. Probes are in [`named-conditions/`](named-conditions/), run with the
release CLI built at `e31688882b` (before SW-7628, which changed how the
unnamed form is checked, not what it accepts in these files).

Marks: **[run]** checked or counted today with that compiler or a script;
**[web]** read on the page linked, through a tool that summarises, nothing
compiled; **[guess]** reasoning or an estimate, not run.

## 1. The first page

**The problem.** `if i < xs.length && xs.getLt i == x then …` checks: the
right side is checked knowing the left. Put a name on the condition, `if h:
i < xs.length && xs.getLt i == x then …`, and it is refused with
`E-AUTO-STUCK`, because with a name the condition is the proposition `a ∧ b`
and each side of `∧` is a proposition on its own. The same happens for a
named `||`, and for `∧` in a statement, `(h: i < xs.length ∧ xs.getLt i =
x)`. The message says "establish it first, with `if h: …`", which is no help:
the user did write `if h:`. **[run:** `named.sw`, `named-or.sw`,
`statement.sw`**]**

**How often it bites.** Not once in the code we have. **[run]** Across
`aoc/`, `games/rogue`, `tools/fmt` and std (1,260 `.sw` files) there are 244
named `if`s. Four have `∧` in the condition, all with sides that don't need
each other. Eight are a named `if` nested straight inside another; in none
does the inner condition need the outer's proof. No code nests, or drops a
name, to get round this (§3).

**Why a name is rarely needed.** The unnamed form already does most of what
the name was for **[run:** `unnamed-branch.sw`, `plain-and.sw`**]**:

- the `then` branch of an unnamed `if a && b` knows `a` and `b`: `auto` finds
  `i < xs.length` there, and a `decreasing` measure that needs it checks;
- a named `if h: a && b` whose sides don't need each other works, and `auto`
  reads both sides out of `h`;
- nesting, `if inRange: a then if same: b then … else … else …`, gives both
  facts by name, at the price of writing the `else` twice.

So the name is needed only when the branch must pass one of the facts on by
hand, and then nesting does it.

**The recommendation: the cheap answer.** Leave the language as it is and fix
the message, in three small stages (§6):

1. `E-AUTO-STUCK` at the right side of a `∧` or `∨` in a proposition says
   what is wrong and what to write (§5.3): leave out the name, or nest; in a
   statement, two hypotheses or `→`.
2. SW-7691's hint for `!(i < xs.length) || …`, as filed.
3. One gap found on the way, worth more than either message: the `else`
   branch of `if a || b`, named or not, knows nothing, because `auto` doesn't
   take `¬(a ∨ b)` apart into `¬a` and `¬b`. It should, as it does `a ∧ b`.
   **[run:** `or-else-branch.sw`**]**

**Its cost.** About an hour of lanes in all; no kernel change, no std type,
no hash moves, nothing existing changes meaning **[guess]**.

**The case against.** The count is of code written by agents who steer
round what doesn't work, so "nobody needed it" is weaker evidence than it
looks. Service code will validate inputs, and a validation such as "the index
is in range and the entry there is positive", kept as a proof in a record, is
exactly a conjunction whose right side needs the left; today that is two
fields, which is fine, but an `↔` lemma about it can't be stated in one
piece. If that turns up, the answer is §5.2 (Lean's `∃ h: p, q`), and
nothing in the cheap answer gets in its way.

**The kernel is not touched** by any option here. **Unverified:** §7.

**Questions for Matt:** none. The recommendation builds only messages and
one `auto` step; the option that would change what users write (§5.2) is not
proposed.

## 2. What happens today

| Written | Result | Sample |
|---|---|---|
| `if i < xs.length && xs.getLt i == x then …` | checks; `then` knows both sides | `today.sw`, `unnamed-branch.sw` |
| `if h: i < xs.length && xs.getLt i == x then …` | `E-AUTO-STUCK` at `xs.getLt i` | `named.sw` |
| `if h: i >= xs.length \|\| xs.getLt i == x then …` | `E-AUTO-STUCK` | `named-or.sw` |
| `(h: i < xs.length ∧ xs.getLt i = x)` in a statement | `E-AUTO-STUCK` | `statement.sw` |
| `(h: i < xs.length → xs.getLt i = x)` | checks: `→` binds its left | `nested-or.sw` |
| `(inRange: i < xs.length) (same: xs.getLt i = x)` | checks | `nested-or.sw` |
| `!(i < xs.length) \|\| xs.getLt i == x` | `E-AUTO-STUCK` (SW-7691) | `negated.sw` |
| `if a \|\| b then … else xs.getLt i`, `a` being `i >= xs.length` | `E-AUTO-STUCK` in the `else`, named or not | `or-else-branch.sw` |
| `\| j if inRange: j < xs.length => xs.getLt j` | checks: a guard takes a name | `unnamed-branch.sw` |
| `∃ (inRange: i < xs.length) => xs.getLt i = x` | `E-UNIVERSE`: `Exists` ranges over data | `exists-over-proof.sw` |

All **[run]**. The reason for the second row is in `logic.rs`: the `Bool`
reading goes through `short_circuit`, which checks `b` under an assumption of
`a`; the proposition reading builds `And a b`, whose second argument is a
`Prop` that can't mention a proof of the first.

## 3. The count

**[run]** with `named-conditions/`'s method: line patterns over every `.sw`
file, then each hit read by hand. Conditions split over several lines, and
nesting through `match`, are missed.

| | aoc | rogue | tools/fmt | std |
|---|---|---|---|---|
| `.sw` files | 813 | 29 | 197 | 221 |
| named `if`s | 124 | 1 | 5 | 114 |
| named, with `&&` `\|\|` `∧` `∨` | 0 | 0 | 0 | 4 |
| unnamed `if` with `&&` or `\|\|` | 19 | 0 | 186 | 11 |
| an `if` directly inside an `if` | 11 | 0 | 3 | 2 |
| of those, outer one named | 7 | 0 | 0 | 1 |
| of those, inner needs outer's proof and the `else`s agree | 0 | 0 | 0 | 0 |

The three nearest real examples, none of which is this problem; the first two
can already be written shorter (`before-after.sw` has their shapes,
**[run]**):

**aoc 2021 day 15, `tiledLevelAt`** (`Spec/Spec.sw:63`): three unnamed ifs,
`None` written three times.

```
if cave.height != 0 then
  if cave.width != 0 then
    if position.row < 5 * cave.height && position.column < 5 * cave.width then
      levelAt cave { row = position.row % cave.height, … }
    else None
  else None
else None
```

After, today: `if cave.height != 0 && cave.width != 0 && position.row < 5 *
cave.height && position.column < 5 * cave.width then … else None`.

**aoc 2024 day 14, `Space.fromArgs`** (`Day14.sw:29`): two named ifs, the
same `else` twice.

```
if widthPositive: width ≠ 0 then
  if heightPositive: height ≠ 0 then { width, height, widthPositive, heightPositive } else Fail.fail usage
else Fail.fail usage
```

After, today: `if positive: width ≠ 0 && height ≠ 0 then { width, height,
widthPositive = positive.left, heightPositive = positive.right } else
Fail.fail usage`. The sides don't need each other.

**aoc 2021 day 13, `Picture.sw:71`**: `if inY: … then if inX: … then Both inY
inX else A else B`, with different `else`s. It stays nested under every
option.

So the cheap answer is right on this evidence.

## 4. What others do

| System | Right side of `&&` may use the left? | A named hypothesis |
|---|---|---|
| Lean 4 | No: `Bool.and` is a plain function, `∧` plain. Dependent `if h : c` exists. The dependent conjunction is `∃ h : p, q h`, used in core statements (`l[i]? = some a ↔ ∃ h : i < l.length, l[i] = a`) and decided by `exists_prop_decidable` from `Decidable p` and `∀ h, Decidable (P h)` | `⟨hp, hq⟩` |
| Agda | No: `×` is the non-dependent case of `Σ`; "p and q needing p" is `Σ[ h ∈ P ] Q h`. `_×?_` decides the plain one | `(h , k)` |
| Idris 2 | No: `&&` is lazy at run time only; dependent pair `(h : p ** q)` | `(h ** k)`; `soAnd` splits `So (a && b)` |
| Rocq | No: `Program` "does not treat `if` specially"; ssreflect links `&&` and `/\` by `reflect` views | views, `dec` |
| F* | Yes, for `&&`, `/\`, `==>`, `\|\|`, `\/`: the typechecker's `short_circuit` gives each later operand the earlier as a guard. Not stated in the tutorial; read from the source | none: the fact goes to the SMT context |
| Dafny | Yes: `A && B` "is defined when `A` is defined and either `A` evaluates to false or `B` is defined"; `==>` likewise, in specifications too | none |
| Liquid Haskell | Branch conditions are used; `&&` itself not verified | none |
| Why3 | `&&` is asymmetric for splitting a proof (`A` then `A → B`), not for well-formedness | none |

All **[web]**: Lean [Prelude](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Prelude.lean),
[PropLemmas](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/PropLemmas.lean),
[List/Lemmas](https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Data/List/Lemmas.lean);
Agda [Data.Product.Base](https://raw.githubusercontent.com/agda/agda-stdlib/master/src/Data/Product/Base.agda),
[Decidable.Core](https://raw.githubusercontent.com/agda/agda-stdlib/master/src/Relation/Nullary/Decidable/Core.agda);
Idris [Basics](https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/prelude/Prelude/Basics.idr),
[So](https://raw.githubusercontent.com/idris-lang/Idris2/main/libs/base/Data/So.idr);
Rocq [Program](https://rocq-prover.org/doc/V9.0.0/refman/addendum/program.html),
[ssrbool](https://rocq-prover.org/doc/V9.0.0/corelib/Corelib.ssr.ssrbool.html);
F* [VCUtil.fst](https://raw.githubusercontent.com/FStarLang/FStar/master/src/typechecker/FStarC.TypeChecker.VCUtil.fst);
Dafny [reference manual](https://dafny.org/dafny/DafnyRef/DafnyRef) §5.2.1.2-3;
Liquid Haskell [tutorial ch. 3](https://ucsd-progsys.github.io/liquidhaskell-tutorial/Tutorial_03_Basic.html);
Why3 [syntax reference](https://www.why3.org/doc/syntaxref.html).
Not verified: that Lean refuses `if i < xs.size && xs[i] == x` (it follows
from `Bool.and`'s type); whether Liquid Haskell verifies it.

Two camps. The verifiers (F*, Dafny) check left to right everywhere and
never name the fact: there is no proof term to name. The type theories have
names and no left-to-right `&&`: a user nests, or writes a dependent pair
with a binder. Stitchwort's unnamed `&&` is already in the first camp, which
none of the type theories offer. Nobody reads a plain `∧` as dependent when
its right side happens to need the left.

## 5. The options

### 5.1 Read a named `&&` as nested ifs

`if h: a && b then T else E` would become `if l: a then (if r: b then T else
E) else E`.

- **What `h` is:** nothing sayable. Its type would be `a ∧ b` with `b`
  mentioning `l`, which `And` can't hold, and the `else` branch's `¬(a ∧ b)`
  has the same trouble. So `h` needs §5.2's type anyway, or the user names
  each side, `if inRange: a && same: b then …`, which is new syntax for what
  nesting says in one more line.
- **`||`:** `if h: a || b then T else E` is `if l: a then T else if r: b then
  T else E`; `T` is written once but checked in two contexts that share no
  name. No reading of `h` works in `T`.
- **Existing code and hashes:** every named `&&` whose sides are independent
  (the four in std, the JSON codec tests among them) would change term and
  hash, or the reading would depend on whether the right side happened to
  need the left: one spelling, two meanings, chosen by `auto`.
- **When it still fails:** the message would have to explain a rewriting the
  user didn't write.

Not recommended.

### 5.2 A conjunction whose right side depends on the left's proof

Lean's answer: let `∃` bind a proof. `∃ (inRange: i < xs.length) => xs.getLt
i = x`, as a new std proposition (`Exists` takes a `Type`, so not the
existing one, **[run]** `exists-over-proof.sw`):

```
type AndThen (p: Prop) (q: p → Prop): Prop = | BothThen (left: p) (right: q left)
```

- **[run]** (`and-then.sw`): the kernel accepts the type as it is; `h.left`
  proves the bound and `h.right: xs.getLt i [ok := h.left] = x`.
- **What the user writes:** `∃ (inRange: a) => b` where a proposition is
  expected, so D3486's rule by position is untouched and a plain `a ∧ b`
  never changes meaning. In an `if`: `if h: ∃ (inRange: i < xs.length) =>
  xs.getLt i = x then …`. That is longer than nesting, so it earns its place
  only in statements: a conclusion, or one side of `↔`, where two hypotheses
  can't be written.
- **Taking it apart:** `h.left`, `h.right`, `match h with | BothThen inRange
  same`.
- **`auto`:** would need teaching to read `left` out of it, as it does for
  `∧`; today it doesn't (**[run]**: `use` in `and-then.sw` passes `h.left`
  by name).
- **Deciding it:** an instance from `Decidable p` and `∀ (l: p) => Decidable
  (q l)`, as Lean's `exists_prop_decidable`. **[run]**: my attempt at it is
  refused (`and-then-decision.sw`): `q l` and `q (s byComputing)`, the same
  proposition at two proofs of `p`, aren't accepted as equal in the
  elaborator, though the kernel's rule I says they are. That is a bug or a
  limit to look at before this option could be sized.
- **`||`:** the dual is `a ∨ (¬a ∧ b)`, a third type or `Or a (AndThen (¬a)
  …)`; Lean has no special form either.
- **Existing code and hashes:** none move; it is all new names.
- **Cost:** std type, lemmas, decision, binder syntax for `∃` over a
  proposition, `auto` reading, both formatters, guide: a day of lanes
  **[guess]**.

Not recommended now: no statement in the repo wants it yet. It is the right
shape if one does.

### 5.3 Leave it, and say what to write (recommended)

The message at the right side of a `∧` or `∨` in a proposition, when the
goal that failed follows from the left side (the elaborator can test that by
trying the goal under the left side as an assumption, as `short_circuit`
does):

```
[E-AUTO-STUCK] Error: can't decide `i < xs.length` here
  │ if h: i < xs.length && xs.getLt i == x then 1 else 0
  │                        ───────┬───────
  │                               ╰─ the left side, `i < xs.length`, would settle it, but in a
  │                                  named condition each side is a proposition on its own
  │ Note: leave out the name (`if i < xs.length && …`: the right side then knows the left,
  │ and so does the `then` branch), or nest: `if inRange: i < xs.length then if same: … `
```

In a statement the note is instead: "state it as two hypotheses, `(inRange:
i < xs.length) (same: xs.getLt i = x)`, or as `i < xs.length → …`". For `∨`
the note offers the unnamed form or `if outside: a then … else if same: b
then …`.

*As built (SW-7762):* the note says "leave out the name, where no branch uses
it", and that nesting keeps the name, since the unnamed form breaks a branch
that mentions `h`. In a condition of three sides or more, every side before
the stuck one is tried: the nearest alone, then each earlier one alone, then
all together ("an earlier side, `i < xs.length`, would settle it"; "what the
sides before it say, together, would settle it"). There the note prints no
condition to copy, which would leave a side out
(`examples/reject/named-condition-earlier-side-needed.sw`). In a statement,
"state each side as a hypothesis of its own" is offered only where every
side on the way is joined by `∧`; with an `∨` among them the note offers the
implication alone, since separate hypotheses would say that every side holds
(`examples/reject/statement-side-under-or-needs-earlier.sw`).

- **`if` with several conditions, guards, recursion:** all already work
  unnamed, the branch knowing each conjunct (**[run]** `unnamed-branch.sw`,
  `examples/accept/or-right-side-knows-left-is-false.sw`).
- **Existing code and hashes:** nothing moves; only a failing program's
  message changes.

## 6. Stages

| | What | Size | Model |
|---|---|---|---|
| 1 | The message of §5.3 in `E-AUTO-STUCK`, three `examples/reject` files (named `&&`, named `\|\|`, a statement), the sentence in `docs/syntax.md` | about 80 lines of Rust; 25 min | Sonnet |
| 2 | SW-7691's hint for `!(a) \|\| b` | as filed | DeepSeek or Sonnet |
| 3 | `auto` reads `¬(a ∨ b)` in scope as `¬a` and `¬b` (`Or.neither` is there), so the `else` of `if a \|\| b` knows both | near `auto`'s reading of `∧`; 30 min; changes which programs check, so Opus reviews | Sonnet |
| later | §5.2, when a statement first needs it; first the unifier finding | a day | Opus |

No stage touches the kernel or `docs/core.md`.

## 7. Unverified

- The message's test ("the left side would settle it") is described, not
  built; if it costs too much, show the note at every `E-AUTO-STUCK` in the
  right side of a proposition's `∧` or `∨` **[guess]**.
- Stage 3's size, and that reading `¬(a ∨ b)` slows no existing `auto`
  search **[guess]**.
- The count misses conditions on several lines and nesting through `match`.
- Whether SW-7628 changed any of the `[run]` results: it shouldn't have,
  from its description, but the compiler used is from before it.
- Why `and-then-decision.sw` and `match-goal.sw` are refused: reported as
  findings, not investigated.
