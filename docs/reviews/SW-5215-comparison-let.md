# D3816: a comparison function bound by an untyped `let`, used where a `Bool` function is wanted

Fable paper lane, 30 Nov 2026, for SW-5215 (inference needs annotations in proofs). Read-only on
the repo; a few one-file probes were run with the main checkout's existing release binary (built
30 Nov 11:00, `main` at `09b83c12a`) and with Lean 4.35.0 from nixpkgs. Probe files:
`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/d3816/`
(`probe/*.sw`, `t*.lean`).

## Recommendation in short

**The problem.** `let overOne := entry => entry.snd > 1` followed by `xs.count overOne` is
refused, while the same lambda written inside the call works. In Matt's 2018 day 3 proofs this
cost 12 `let name: … → Bool :=` annotations in one day (8 on a lone comparison).

**The change.** Option B, which is what Lean 4 does (measured, below): where a function returning
`Bool` is expected and the function given returns a proposition with a decision procedure, it is
read as `x => f x`, decided. That is today's rule, "anywhere a `Bool` is expected a decidable
proposition is decided", carried through a function's result. It needs two gaps in the existing
waiting machinery closed first (findings 1 and 2), because with them open B's reading works in
programs but not in proofs for exactly the day 3 shape. If those fixes are not done within about
2 hours of agent time, fall back to option D in its full-type form, which is measured to work
today because it is the hand annotation.

**What it should do.** `xs.count overOne`, `xs.filter isSmall` for a `def isSmall (n: Nat): Prop`,
and `xs.zipWith ys less` all check, with no annotation, and no program that checks today changes
(B fires only where there is an error now). The `let` stays a proposition, so one name serves both
as a `Bool` function (`filter overOne`) and as a predicate (`List.All overOne xs`,
`(h: overOne entry)`). Estimated: B itself 45 to 60 minutes on Opus, the two fixes 1 to 3 hours
(uncertain: cause not yet investigated); D instead 1.5 to 2 hours.

Not C, and not E on this ticket (below).

## What was measured

Stitchwort today (probes `a.sw` to `f.sw`):

| Probe | Result |
|---|---|
| `let small := n => n < 3; xs.filter (x => small x)` (B's reading, written by hand) | checks; `byComputing` proves it equal to the annotated version; with the parameter typed, `List.memFilter`'s fact prints the same as the annotated one (`xs.filter (y => y <= 2)`, `_x ≤ 2`), so the decision is the comparison itself (`Nat.leq`), not `d.holds` |
| the day 3 shape `entry => entry.snd > 1`, `entries.filter (entry => overOne entry)`, `.count`, two arguments with `zipWith`, a `def isSmall: Prop`, a body `x ∈ seen` | all check and their tests pass (`b.sw`) |
| mixed use: `let small := (n: Nat) => n < 3`, then `let asProp: small x := less` and `List.memFilterIntro xs (y => small y) member asProp` | checks (one name, both readings) |
| the same with `let small: Nat → Bool`, then `List.All small xs` | refused: `Nat → Prop` expected, `Nat → Bool` found |
| B's reading in a proof, parameter **typed** (`(e: (Text, Nat)) => e.snd > 1`): `List.memFilter entries (e => overOne e) member`, and `rewrite List.lengthFilter entries (e => overOne e)` | both check (`f.sw`) |
| B's reading in a proof, parameter **untyped** (the day 3 shape) | both fail, even after an earlier stand-alone `entries.filter (e => overOne e)`: `expected entry ∈ entries.filter (e => 1 < e.snd)`, found `… (e => 2 <= e.snd)`; and `rewrite` looks for `(entries.filter (e => _)).length` (`d.sw`, `e.sw`) |
| result written `Bool`, parameter untyped (`e => (e.snd > 1: Bool)`; what C, or a D that fixes only the result, would produce) | `List.memFilter` checks; the `rewrite` fails the same way (`e => _`), also after an earlier stand-alone use (`e.sw`, `f.sw`) |
| fully annotated `let overOne: (Text, Nat) → Bool` (what D with the whole expected type produces) | both check |
| `let small := n => n < 3; let asProp: small x := less` | refused: `expected x < _` (the literal still waiting); with `(n: Nat) =>` it checks (`c.sw`) |

So the Opus lane's "B gives `d.holds`, not `Nat.leq`" is right only while the `let`'s body holds
something waiting (`entry.snd` on an unknown `entry`); with the parameter's type known the term is
the same comparison as the annotated one.

Counts (grep, 30 Nov):

- `let name: … → Bool :=` in `aoc/` 3, `games/rogue` 0, std 1, `tools/` 0, `examples/` 2. None of
  aoc's three is a lone comparison lambda (two `∧` bodies, one section). Matt's day 3 alone has 12
  (Part1 1, Quadtree 4, Sweep 3, Fabric 4): 8 lone comparisons, 2 `&&` bodies, 2 `.all (…)`
  bodies. The last four are `Bool` already by the documented rule, so those annotations may be
  for the parameter's type or from habit (not tested).
- Unannotated `let`-bound lambdas whose body is a lone order comparison: 0 in `aoc/`,
  `games/rogue`, std and `tools/`; 1 in `examples/` (`reject/lambda-comparison-is-prop.sw`, this
  very error). Unannotated `let x := a < b` (not a function): 0 outside `examples/`; every real
  one is a `&&`/`||` compound.
- `let name: … → Prop :=`: 61 in `tools/`, 1 in std, 0 in `aoc/`; none has a lone comparison body
  (they are `pre`/`post` predicates with `∧`, `≠`).

## What the other languages do (checked against sources, 30 Nov 2026)

**Lean 4** does option B, for one-argument functions.
- `instance Decidable.predToBool (p : α → Prop) [DecidablePred p] : CoeDep (α → Prop) p (α → Bool) := ⟨fun b => decide <| p b⟩`
  (`src/Init/PropLemmas.lean:692-693`, leanprover/lean4 at `c5678e73`). Beside it are
  `decPropToBool` (`Prop` to `Bool` by `decide`) and `boolToProp` (`b = true`)
  (`src/Init/Coe.lean:306-313`). `List.filter` takes `p : α → Bool`
  (`src/Init/Data/List/Basic.lean:483`).
- Run on Lean 4.35.0 (`t.lean`, `t3.lean`): `let small := fun x => x < 3; xs.filter small` is
  accepted and prints as `let small := fun x => x < 3; List.filter (fun b => decide (small b)) xs`:
  the `let` stays `Nat → Prop`, the use is wrapped. `xs.filter isSmall` for a `def isSmall : Prop`
  with a `DecidablePred` instance is accepted the same way. A use of `small` both in `filter` and
  under `∀ x ∈ xs, small x` is accepted. A `p : Nat → Prop` with no instance is the ordinary
  mismatch error.
- Two arguments are not covered: `List.zipWith less xs ys` with `less : Nat → Nat → Prop` is
  "Application type mismatch" (`t4.lean`).
- The reverse (a `Bool` function where a predicate is expected) exists as `boolPredToPred` but is
  deliberately not an instance: "This should not be turned on globally as an instance because it
  degrades performance in Mathlib" (`src/Init/Data/Bool.lean:668-674`). That is a cost of Lean's
  instance search, not of the idea.
- Lean also has a body-first `let`: `let_delayed small := fun x => x < 3; xs.filter small` prints
  as `have small := fun x => decide (x < 3)`, the annotated term (`t3.lean`; `Binders.lean`, cited
  in `docs/proposals/postponement.md` [L4]). Stitchwort decided against a body-first `let` in
  D2011 (postponement.md §5.14).
- `xs.map (fun x => x < 3)` with nothing asking is a `List Prop` in Lean too (`t2.lean`).

**Agda** (agda-stdlib at `cafea689`): no bridging; two names. `_<_`/`_≤_` are relations,
`_≤ᵇ_ : ℕ → ℕ → Bool` is the test (`src/Data/Nat/Base.agda:47,56,60`); `filter` takes a
`Decidable P`, `filterᵇ` an `A → Bool` (`src/Data/List/Base.agda:366-373`).

**Idris 2** (at `95c980fc`): `(<) : ty -> ty -> Bool` (`libs/prelude/Prelude/EqOrd.idr:121`),
`filter : (p : a -> Bool) -> …` (`Prelude/Types.idr:537`), and proofs use the separate types
`LTE`/`LT` (`libs/base/Data/Nat.idr:107,159`). The question doesn't arise: the comparison is a
`Bool` from the start, and proofs pay for it.

Stitchwort's model ("a comparison is a proposition, decided where a `Bool` is expected, as Lean's
`decide` coercion does", docs/syntax.md) is Lean's, and Lean completed it with B.

## The options as a user's mental model

**A, keep.** The rule is "a comparison is a `Bool` only where a `Bool` is asked for at the place
it is written". It is one rule, but a reader has to know that a `let` cuts off the asking, and
that the lone comparison is the odd one out among the things written with nothing asking: today
`let b := x < y && y < z`, `let b := x < 3 ∧ 1 < x` (`examples/accept/and-or-not.sw:56`, "A Bool
in a let"), a chain `x < y < z`, a section `(< 3)` (SW-930) and `==` are all `Bool`s there
(`logic.rs` `infer`: "With nothing expected: the `Bool` reading, or failing that the
proposition"), and only `x < y` alone is a proposition. The compiler already carries three notes
and three reject examples for this trap (`check.rs:1657`, `:1668`, `:9462`;
`examples/reject/lambda-comparison-is-prop.sw`, `-list-prop.sw`, `-count.sw`), which says how
often it is met.

**B, decide at the use.** "A function that returns a decidable proposition can be used wherever a
function returning `Bool` is wanted." One sentence, not about `let` at all: it covers a `let`, a
`def`, a parameter `p: Nat → Prop`, any number of arguments. A binding's type never depends on
later code, there is no order dependence, and one name works both as a test and as a predicate
(measured above; under C or D the second use of a mixed pair is refused). The cost to the model:
hover on `overOne` says `→ Prop` although it sits in `filter`; hover on the use should say what
was done ("used as `entry => overOne entry`, decided"), as hover does for a built fact (D3549a).

**C, the comparison waits.** "A comparison nobody has asked anything of yet is whatever its
first use asks for; a proposition if nothing does." It matches the rule record and number literals
follow (they wait for "how a `let` is used"), which is its appeal. Against it: the first use wins,
so adding `if small 2` above `List.All small xs` breaks the later line; and it is stated for
comparisons, so `let known := x => x ∈ seen; xs.filter known` (membership, not a comparison) is
still refused unless every decidable proposition waits.

**D, retry.** To the user the same as C in the failing case: "an untyped `let` function is read
as a `Bool` function if the declaration needs it to be". It is about `let` only, it is the third
"check again after a failure" mechanism (after SW-944 and D3549a), the binding's type depends on
later code, and a mixed use fails. In return the result is exactly the hand-annotated program,
and no accepted program changes.

## C's meaning changes: bad, or more consistent?

Should `let small := n => n < 3` be a `Bool` or a proposition in the end state? Neither, fixed:
the useful answer is "a proposition that turns into a test wherever one is wanted", which is what
a non-function `let ok := a < b` already is (a `Prop` variable used as an `if` condition or a
`Bool` argument is decided there, D2035). The function case is the only place that on-demand
conversion is missing; B supplies it and keeps the proposition, which is the form that loses
nothing (it can be decided at each use, and used as a predicate). C and D instead pick one of the
two for the whole declaration.

C's changes to accepted programs (`let small := n => n < 3; if small 2 …` becomes a `Bool`
function because `if` tries `Bool` first) are harmless in themselves: both compute the same, and
a proof's `if h: small 2` gets a test fact that reads as the same proposition. They affect almost
nothing measured: no unannotated `let`-bound lone-comparison lambda exists outside `examples/`.
So the changes are not the argument against C. The arguments are the first-use-wins rule above
and the cost below.

What a waiting comparison would touch: not theorem statements, binder types, `∀`/`∃` bodies or
`test` (an expected type or a condition is known there); not `&&`, `||`, `∧`, chains (already
`Bool`-first). It would touch every lone comparison written with nothing asking: `let` values,
bodies of lambdas passed to generic functions (`xs.map (n => 9 < n)`), tuple and list elements,
and then everything that looks at such a term before it settles: `if`, `match` on it, a type
ascription `(h: small k)`, `rewrite` rules, `auto`, error messages.

## Feasibility and cost (agent time)

- **A**: nothing.
- **B**: a new coercion in `check.rs` `compare_named`, beside `effects::coerce` (the existing
  function coercion, for ability rows): expected `(x…: A…) → Bool`, found `(x…: A'…) → Prop`,
  explicit parameters only, domains unified, then the synthetic `x… => f x…` checked against the
  expected type so the existing `decide_to_bool`/`decide_or_wait` path does the rest; in a
  transaction, so that with nothing to decide the present mismatch error stays (its note reworded
  to say nothing decides `f x`). About 60 to 100 lines, examples, docs/syntax.md and the guide:
  45 to 60 minutes on Opus (it generates terms, so Opus's review rule applies). **Plus** findings
  1 and 2, without which the day 3 proof still needs its annotation or a typed parameter: 1 to 3
  hours, uncertain until someone has looked at why.
- **C**, narrow (only the result of a `let`-bound lambda): the body becomes a queued item whose
  type is an unknown, resumed when that is solved, with a default in the ladder. The queue has the
  pieces (`check.rs` `Decide`, `queue.rs`), but an item whose *type* is unknown is new, and each
  part that reads a term's shape needs a rule. 2 to 4 hours on Opus with a real chance of not
  converging. The measured `rewrite` failure on `e => (e.snd > 1: Bool)` is the same family and
  would remain. **C in general** (every lone comparison): the size of postponement stage 4, where
  making number literals wait took three attempts because of the shape readers
  (postponement.md, "Stage 4, second attempt: stopped": "patched these one at a time and didn't
  converge").
- **D**: the retry loop exists (`lib.rs` `local_retries`, `build.rs`: a diagnostic names a site,
  the declaration is checked again from clean state with something allowed there). D adds a second
  kind of site: the mismatch in `compare_named` whose found term is a `let`-bound variable with an
  unannotated lambda value records the `let`'s span and the expected type; the retry checks that
  `let` against it. Use the **whole** expected type, not only "result is `Bool`": the result-only
  form leaves the parameter waiting and fails in `rewrite` (measured). The expected type has to be
  carried as a term valid at the `let` (no unknowns left, nothing bound after the `let`);
  otherwise no retry and today's error. If the retry fails, report the first error. 1.5 to 2 hours
  on Opus. Each declaration it fires in is checked twice.

## Interactions

- **Hover and goals.** B: `overOne: (Point, Nat) → Prop`; goals show the filter's function as the
  lambda (`xs.filter (e => 2 <= e.snd)`), which is also what the annotated version shows today,
  since a `let` is transparent. D: hover shows `→ Bool`, as annotated; it should say the type came
  from the use. Seen in passing: `n < 3` as a `Bool` prints as `n <= 2`, and `e.snd > 1` as
  `2 <= e.snd`, in both forms (existing behaviour).
- **Errors.** B: with no decision procedure, keep E-TYPE-MISMATCH and say what couldn't be
  decided. `examples/reject/lambda-comparison-is-prop.sw` moves to accept; the `List Prop` notes
  stay (B doesn't reach `xs.map (n => 9 < n)`). D: a failed retry must report the first attempt's
  error, as `build::again` does.
- **Formatter.** No syntax changes, so neither formatter changes.
- **Proofs about the `Bool` form.** B and the annotation give the same facts once the parameter's
  type is known (measured). D gives the annotated program itself.
- **Kernel.** None: all four produce ordinary terms.

## Options not on the list

- **E: a written lambda's lone comparison is a `Bool` when nothing has fixed its result**, as a
  section's is (SW-930; this is D2098's option (b), left as "a possible follow-up"). Deleting one
  condition in `settle_section_comparison`. It would fix day 3, make sections and lambdas agree,
  and make `xs.map (n => 9 < n)` a `List Bool`, which B, C-narrow and D don't. But it changes
  accepted programs, moves the trap to the other side (`let p := n => n < 3; List.All p xs` is
  refused), and doesn't help `x => x ∈ seen`. It is a separate question about the default, worth
  asking on its own after B, with a measured run of what changes; not part of this decision.
- **F: body-first `let`** (Lean's `let_delayed`): rejected in D2011; it would make every `let`
  opaque while its body is checked.
- **B′: the mirror of B**, a `Bool` function where a predicate is expected read as
  `x => f x = True` (D3482 carried through a function). Today only the written `n => isSmall n`
  does it. Natural for symmetry, and it would remove the `List.All small xs` refusal above; a
  separate small decision.

## The strongest case against B

B's reading does not work today in proofs for the shape that raised the question: with the
parameter's type left to the use (`entry => entry.snd > 1`), both proof steps tried fail, and the
cause hasn't been investigated, so the 1 to 3 hours is a guess. D is known to work, because it
produces the program Matt wrote by hand, and is bounded. Someone who wants day 3 free of
annotations with certainty, and doesn't mind a rule about `let` only, should pick D. The reply is
that the two gaps are defects whoever wins (the hand-written `e => overOne e` is legal today and
meets them), that D would leave `def` predicates, parameters and mixed uses refused, and that a
third retry mechanism is a lasting cost where B is a plain coercion; and D remains the fallback.

## Findings worth tickets

1. **A decision made on a `let` body that is still waiting gives a different, unmatched term.**
   `let overOne := e => e.snd > 1` then `List.memFilter entries (e => overOne e) member` with
   `member: entry ∈ entries.filter (e => e.snd > 1)`: refused, `expected … (e => 1 < e.snd)`,
   found `… (e => 2 <= e.snd)`, also after an earlier stand-alone use has fixed `e`'s type. With
   `(e: (Text, Nat)) =>` it checks. Repro: `d3816/probe/d.sw`, `e.sw`.
2. **A `rewrite` rule that mentions a `let` whose lambda had a waiting part never sees it
   settled.** `let overOne := e => (e.snd > 1: Bool)`, an earlier `entries.filter overOne`, then
   `rewrite List.lengthFilter entries overOne`: "found no `(entries.filter (e => _)).length`".
   Repro: `d3816/probe/f.sw`.
3. **A waiting literal isn't settled when the `let` is applied in a type.**
   `let small := n => n < 3; let asProp: small x := less` with `less: x < 3`: `expected x < _`.
   Repro: `d3816/probe/c.sw`.
4. Day 3's `&&` and `.all` lets (Sweep.sw:156, :253; Fabric.sw:166, :203) are probably `Bool`
   without their annotations; worth trying when the day is merged.
