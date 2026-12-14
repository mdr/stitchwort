# Proofs that reach inside a definition, and termination proofs kept apart

**Status:** design note, 14 December 2026 (SW-6975, an AoC session
finding). Paper lane: nothing was run. Code read at `4bb90d5ce`; claims are
**[source]** (file:line) or **[inferred]** (with what would settle them).
The AoC session's report (AoC commit `0cf684a8e`) is not in this clone or
any clone this user can read, so the day 9 and day 4 programs below are
the shape the brief describes, not quoted from that commit. Questions for
Matt: D4093 to D4095 (§7).

## In plain words

**The problem.** Matt's goal: "We shouldn't have to make changes to a
program to prove things about it." A program written naturally names its
steps with `let`:

```
def Board.settlePockets (board: Board) (loopTiles: Set Position) (known: Map Position Shape): {Fail} Map Position Shape
    decreasing (board.openTiles known).size
:=
  let open := board.openTiles known
  if open.isEmpty then known
  else
    let pockets := Graph.fromNeighbours (…) open.toList |> .components
    let chains := chainEnds known
    let agreed := pockets.flatMap (pocket => …)
    let settled := known.union agreed.toMap
    if (board.openTiles settled).size < open.size then board.settlePockets loopTiles settled
    else board.searchRest loopTiles known chains open
```

A proof needs to say things about `settled` ("a round keeps every known
shape"), but nothing outside the definition can name it. So the proof
keeps its own copy of those lines as a definition (`settleRound`), ties it
to the program with a conversion step, and someone must keep the two in
step by hand. Day 4 does the same with `shortestPeriod` and `periodFits`,
copies of `fewestInstructions`' `goodShift` and `printableIn` lets. In
this clone the copy is still on the program side (`settleRound`,
`aoc/src/Aoc/Year2026/Day09/Day09.sw:278-297`; `shortestPeriod` and
`periodFits`, `Day04/Periodicity/Periodicity.sw:49-57`), which is the
reshaping the AoC session is unwinding. Even with the copy, statements
still write the `pockets` value out in full
(`Day09/Proofs/Part2.sw:153-155`, again at 785-787), and `settleSome`
writes out the body below `open` (`Part2.sw:851-860`).

**The change.** Let a proof name a `let` from outside, as it already names
a local `def` (`Region.fewestInstructions.shortestPathLengthToShelter`) or
a local method (SW-6886): `Board.settlePockets.settled board loopTiles
known`. The name means a definition the compiler makes, on demand, from
the program's checked term, the same way it makes `f.time` today. The
program, its term and its hash don't change.

**What it should do.** Day 9's `settleRound` and day 4's
`shortestPeriod`/`periodFits` copies go; the lemmas are stated about the
program's own `settled`, `pockets`, `goodShift`, `printableIn`. When the
program changes a `let`, the lemmas about it see the new value: they
either still check, or fail at the lemma that no longer holds; when it
renames or removes the `let`, the name stops resolving, at the proof. We'd
know it works when the two days' proof-side copies are deleted and their
proofs check (the AoC session's work, not this note's stages).

**Termination (finding 2)** needs no language change: a namespace already
spans several files whose declarations see each other in any order
(`docs/syntax.md:491`), so `searchFrom`'s lemmas can move from
`Search.sw` to a sibling file of the same namespace today. A proof
*namespace* can't supply them, because the proofs import the program
(`E-NAMESPACE-CYCLE`); making that possible (proof obligations left open
and proved later, as in Rocq's `Program`) is a trust question, D4095, and
I recommend against it for now (§6).

## 1. How local definitions get outside names today

- A local `def go` is elaborated where it's written, recorded as a
  `Draft`, and lifted to a top-level definition `owner.go` taking the
  variables it captures as leading parameters
  (`crates/elab/src/local.rs:4-10`, `crates/elab/src/lift.rs:1-28`).
  Captures are "the variables each helper uses", closed under their
  types and the helpers it calls (`lift.rs:13-18`); `let`s in scope are
  among them, passed as variables so the call shares the value
  (`lift.rs:648-659`, `spine`). The owner's term calls `owner.go c₁ … cₖ`.
  So a local def's outside name is a real global, and naming it from
  outside is ordinary name lookup.
- SW-6886 (`1a9b92c17`) only changed the parser so `total.Shape.score`
  reads after a lowercase name (`crates/syntax/src/parser.rs:5266-5274`);
  the global `Main.total.Shape.score` already existed (its hash snapshot
  in the same commit).
- A plain `let` is not lifted: it stays a kernel `Term::Let` in the
  owner's body (`crates/core/src/term.rs:264`). Nothing global stands for
  it, so there is nothing to name.
- **The precedent that fits:** `f.time` is made *on demand* from the
  kernel's checked body, not the source (`crates/elab/src/time.rs:1-25`):
  before a declaration is checked, the time functions it names, as a name
  or as a field of `f`, are made and kept in scope
  (`time.rs:101-105`, `ensure_named_times` at `time.rs:293-327`, called
  from `module.rs:3397` and `:3409`). Each is "an ordinary definition the
  kernel checks: a wrong derivation gives a wrong count, never an unsound
  logic" (`time.rs:22-24`). A session that never names one pays nothing.
  Its memo is keyed by the owner's declaration (`time.rs:316-318`, a
  `HashKey::Def` read), so the check cache already knows a namespace that
  names `f.time` depends on `f`'s body.
- In a `decreasing` definition the body is elaborated as `f.%step x
  %rec` (`crates/elab/src/decreasing.rs:9-16`), and `f.unfold` states `f x
  = f.%step x (y => f y)`; so a `let` in such a body lives in `f.%step`.

## 2. Options for naming a `let`

### Option A: derived let definitions, made on demand (recommended)

`f.x`, where `f` is a definition with parameters and has no member,
local definition or derived function called `x`, and its body has exactly
one plain `let x := v`, means a definition `f.x` the compiler makes from
`f`'s checked term:

- **Parameters** (D4094): all of `f`'s parameters, in order, then the
  variables bound between `f`'s header and the `let` that `v` uses (a
  lambda's parameter, a pattern variable, an `if h:` or `match e:` fact, a
  variable an effect's `let` bound), in scope order.
- **Body:** `v`, with each earlier `let y` that `v` uses replaced by its
  own outside name, `f.y` on the same arguments. So `f.settled board
  loopTiles known` is `known.union (f.agreed board loopTiles known).toMap`:
  it shares the earlier names and reads like the program.
- **Where it's looked for:** `f`'s body, its local definitions' bodies
  (`f.go.x`, so a local def's `let` is `f.go.x`), the `match`es lifted out
  of it, and `f.%step` for a `decreasing` `f`, with `%rec y p` replaced by
  `f y` (as `f.unfold` drops the proof, `decreasing.rs:25-26` and
  decreasing-with-hypothesis.md §2).
- **With it, an equation:** naming any `let` of `f` also makes
  `f.withLets`, `f params = body'`, where `body'` is `f`'s body with each
  `let`'s value replaced by its outside name (`let settled :=
  Board.settlePockets.settled board loopTiles known; …`). It is proved by
  the kernel by conversion (unfolding the derived definitions gives the
  body back), so **a wrong extraction is caught by the kernel**, not
  trusted (§4). For a `decreasing` `f`, by `f.unfold` and then conversion.
  This is the equation a proof needs to move between `f` and its parts;
  `settleSome` (`Part2.sw:848-860`) becomes it.

**Errors** (each loud, never a choice, D2543):

| Case | Result |
|---|---|
| no `let x` in `f` | `E-UNKNOWN` as today, with a note listing `f`'s `let`s |
| two `let x` (two arms, or a shadowed one `L-SHADOW` already hints about) | an error naming both lines; stage 1 offers no way to pick one |
| `x` is both a `let` and a local `def` of `f` | ambiguous, error |
| a `let` that runs an ability (`let x := xs.head.orFail "…"`) | refused: its value is a computation, not a value; the variable it binds is still a parameter of later lets' names |
| a destructuring `let (a, b) := …` | refused in stage 1 (it is a `match` underneath) |
| `f` is a constant (no parameters) | `c.x` stays a dot call on `c`'s value, as `c.time` does (`time.rs:348-350`) |
| `x` is `time`, `failTime`, `unfold`, `eqN`, `withLets` | the derived member keeps its meaning; that `let` can't be named |

**Day 9, program untouched** (as above), and its proof:

```
theorem roundSettled ∀ (grid: Grid Tile) (known: Map Position Shape) (settled: Settled grid known):
    Settled grid (Board.settlePockets.settled (Board.ofGrid grid) (traceTiles grid) known) := …

theorem roundGet ∀ … (got: (Board.settlePockets.settled board loopTiles known).get position = Some shape):
    known.get position = Some shape
      ∨ ∃ (pocket: Set Position) (found: List (Map Position Shape)) =>
        pocket ∈ Board.settlePockets.pockets board loopTiles known
        ∧ (board.pocketProblem loopTiles known (chainEnds known) pocket).solutions = Complete found
        ∧ (position, shape) ∈ agreedShapes pocket found := …

theorem settleProgress ∀ (board: Board) (loopTiles: Set Position) (known: Map Position Shape)
    (empty: (Board.settlePockets.open board loopTiles known).isEmpty = False)
    (less: (board.openTiles (Board.settlePockets.settled board loopTiles known)).size
      < (Board.settlePockets.open board loopTiles known).size):
    Fail.toResult (() => board.settlePockets loopTiles known)
      = Fail.toResult (() => board.settlePockets loopTiles (Board.settlePockets.settled board loopTiles known)) :=
  rewrite Board.settlePockets.withLets board loopTiles known then …
```

`settleRound` and the two written-out copies of `pockets` go. `open` takes
`loopTiles` though it doesn't use it: every name of the definition takes
all of its parameters, so a statement doesn't change when the program
starts using one (D4094).

**Day 4.** The program, as the AoC session wants it (shape from the
brief):

```
def fewestInstructions (barcode: Barcode): Nat :=
  let goodShift := mismatches (barcode.map stripeCode) |> .map (count => count == 0) |> Array.fromList
  let printableIn := (period: Nat) => List.stepRange period barcode.length period |> .all (shift => goodShift.getOr shift False)
  (barcode.fewestPossible ..< barcode.length).find printableIn |> .getOrElse barcode.length
```

The proof today (`Periodicity/Proofs/Correct.sw`, `Solver.sw:90-94`)
abstracts the counts by stating everything about `shortestPeriod … counts`
and swapping `mismatches` for `trueMismatches` with `Eq.cong`. With
option A: one lemma `goodShiftTrue: fewestInstructions.goodShift barcode =
goodShifts barcode` (from `mismatchesTrue`); `periodFitsIff` is stated
about `fewestInstructions.printableIn barcode period`, whose body mentions
`fewestInstructions.goodShift barcode` (so the lemma rewrites it there);
and the top step is `rewrite fewestInstructions.withLets barcode,
goodShiftTrue barcode` followed by today's `List.findCongMem`. The copies
`shortestPeriod` and `periodFits` go. [inferred: that `rewrite` reaches
`f.goodShift barcode` inside `f.printableIn`'s unfolded body; if not, the
lemma is stated on the unfolded form, one line more.]

**Terms and hashes.** `f`'s term and hash don't change, for any program.
The derived `f.x` and `f.withLets` are new globals made in the namespace
that names them, as `f.time` is, keyed by `f`'s hash; programs that don't
name a `let` see nothing new.

**Tied to the program.** The name is computed from the program each check,
so there is no copy to go stale: a changed value flows into every lemma
about it; a renamed or removed `let` is an error at the proof that names
it; a new parameter use changes nothing (all parameters are taken), a new
binder use adds a parameter (loud).

**Soundness.** Nothing new is trusted. `f.x` is an ordinary definition
the kernel checks; `f.withLets` is a theorem the kernel checks by
conversion, so if extraction took the wrong subterm or abstracted the
wrong variables, `f.withLets` fails to check instead of a lemma silently
being about the wrong value. The one residual trust: a theorem about `f.x`
alone, never connected to `f` through `f.withLets` or conversion, is
believed to be about the program's `let` because of its name. That is the
same trust a reader puts in `f.time` (`time.rs:22-24`), and the audit can
check every derived name against its `withLets`, as `cost_audit.rs` does
for times.

**Formatters (D3688).** No syntax: `Board.settlePockets.settled` is a
qualified name and `settlePockets.settled` a name with a field, both read
and printed today by both formatters, and `tools/fmt`'s slices are
untouched. Only resolution changes.

**Cost.** On demand, one walk of `f`'s checked term per named owner, one
conversion check for `f.withLets`. Nothing for programs that don't use it.

### Option B: elaborate a `let` whose value is a lambda as a local `def`

`let printableIn := (period: Nat) => …` would be lifted to
`fewestInstructions.printableIn` like a local def. It changes the owner's
term and hash for every program with such a `let` (migration cost doesn't
count, D2303, but it is a different program: a global call instead of a
closure), and covers only lambdas: day 9's `settled`, `pockets`, `open`
and day 4's `goodShift` are values. Option A already gives a lambda `let`
an outside name whose application reduces by beta, so B adds nothing A
lacks. **Rejected.**

### Option C: a tactic that unfolds and names the parts

Something like `unfold settlePockets naming open, settled`, giving the
proof local names with equations, as Lean's Mathlib `extract_lets` does:
from `h : let x := v; b` it "introduces a new local definition `x := v`"
and leaves `h : b`, and on the goal acts as "a weaker form of `intros`"
([Mathlib, `ExtractLets.lean`](https://github.com/leanprover-community/mathlib4/blob/600a5fa3828fef53b2fa20d30dc8e1fb51ce0f98/Mathlib/Tactic/ExtractLets.lean)).
It only works inside a proof: a theorem's *statement* still can't say
`settled`, and that is what `roundSettled`, `roundGet` and `settleProgress`
need. So it doesn't remove the copies. With option A, `rewrite
f.withLets` already does this tactic's job. **Not recommended**; revisit
only if proofs want local names without the global ones.

### Option D: keep the copies, but check them

`@[mirrors Board.settlePockets.settled] def settleRound …`, checked by
conversion against the `let`. Drift becomes an error at the copy rather
than at the bridge, but the copy is still written and maintained by hand.
**Rejected**: it doesn't meet the goal.

### How Lean does it

Lean has no outside name for a `let` in a definition. Proofs unfold the
definition and handle the `let`s in the goal (zeta-reduction, or
Mathlib's `extract_lets`, above), and anything to be stated about a step
is written as a separate definition: Lean's answer is option C plus the
copy. `let rec` and `where` helpers, like Stitchwort's local defs, "are
lifted out of their context, introducing parameters for captured free
variables as necessary"
([Lean reference, recursive definitions](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/)).
Option A goes further than Lean, using a mechanism Stitchwort already has
(`f.time`).

## 3. Calls I made (reversible, implementation)

- Made on demand, as `f.time`, not eagerly for every `let` (which would add
  a global per `let` to every check and every hash listing).
- `f.withLets` is made whenever any `let` of `f` is named, since it is
  what ties the parts back; its name is mine to change.
- Ambiguous names (two `let x`) are an error in stage 1. A way to pick one
  (by arm) waits for a case in AoC or std; `L-SHADOW` already discourages
  the nested kind.
- Effectful and destructuring `let`s are refused in stage 1, each with a
  message saying so; they are additions later, not narrowings of a proved
  tool.
- Dot form (`board.settlePockets.settled loopTiles known`) is not in stage
  1: it would need dot lookup to try a compound member name. Statements
  write the qualified name.

## 4. Risks

- **The extraction walk.** Lets can sit in lifted matches, local defs and
  `f.%step`; the walk must follow the owner's helpers. A miss is an
  "unknown name", loud. A wrong subterm is caught by `f.withLets` (§2).
- **`decreasing` owners.** `%rec` inside a `let`'s value becomes `f`; the
  equation goes through `f.unfold`. [inferred: that conversion closes
  `f.unfold`'s right side against `body'` after unfolding `f.%step`;
  stage 1's accept example with a `decreasing` owner settles it.]
- **Effects.** In a `{Fail}` body, a pure `let` stays a `Term::Let`
  inside the bind continuations [inferred from effectful-let-facts.md; an
  accept example of day 9's shape settles it]; the bound variables of
  effect `let`s become parameters.
- **Cache.** A namespace naming `f.x` depends on `f`'s body, the same
  dependency `f.time` and `byComputing` on `f` already record.

## 5. Termination proofs apart from the program (finding 2)

**The problem.** `searchFrom`'s call needs `primeStillAhead`
(`Day04/Periodicity/Search.sw:141-151`), a 23-line lemma
(`Search.sw:180-203`), along with `primeAhead`, `PrimeAhead`, `rootFromFinds`
and friends, so `Search.sw` is half program, half lemmas.

**What can't move.** The lemmas mention program definitions (`rootFrom`,
`searchLimit`), and the program uses them, so a proof *namespace*, which
imports the program, can't supply them: that is a namespace cycle
(`docs/codes/E-NAMESPACE-CYCLE.md`). At the level of declarations there is
no cycle (`rootFrom` ← `primeStillAhead` ← `searchFrom`); the cycle is
only namespace-sized. Also the ghost parameter `ahead: PrimeAhead …` is
not a proof artefact to remove: `searchFrom` terminates only given it
(for an odd `size` no such prime exists, `Search.sw:135-137`), as Dafny
would need a `requires` clause.

**Options.**

1. **Another file of the same namespace (works today).** Files with the
   same namespace are one module whose declarations see each other in any
   order, checked by dependency (`docs/syntax.md:491`, `:312`;
   `crates/elab/src/module.rs:19-22`). So `Periodicity/SearchFacts.sw` with
   `namespace Aoc.Year2026.Day04.Periodicity` can hold `PrimeAhead`,
   `primeAhead`, `primeStillAhead`, `rootFromFinds` and the rest, and
   `Search.sw` keeps the program. No language change, no hash change for
   anything but the moved declarations' file positions. [inferred: that
   per-file `import`s need copying to the new file; each file has its own
   imports, syntax.md:491.]
2. **A named proof in the header**, `decreasing searchLimit size bound -
   multiple using [primeStillAhead]`, so the body passes `_` for the ghost
   argument and `auto` finds it. Cosmetic: the lemma still has to be
   visible, so it still lives in the program's namespace. Today the
   decrease proofs are already lifted to theorems `f.%step.%proofN` "so the
   step mentions the proof by its statement only" (`decreasing.rs:13-16`).
   Not worth new syntax for one call site.
3. **Obligations proved later** (Rocq's model): the program leaves the
   lifted `%proofN` statements as named obligations, and a later namespace
   proves them (`termination searchFrom := …`). In Rocq a `Program
   Definition` is bound in the global environment only once its
   obligations are solved
   ([Rocq manual, Program](https://rocq-prover.org/doc/v9.0/refman/addendum/program.html);
   I didn't confirm the same for `Program Fixpoint`). For Stitchwort this
   means a namespace that checks with an open obligation, an interface that
   says "terminates if X proves it", and a project check that fails until
   it is closed: the checker's notion of "checked" changes, and running the
   program before the proof namespace is checked runs an unproved
   definition. Lean doesn't allow this: `termination_by`/`decreasing_by`
   are clauses of the definition itself
   ([Lean reference](https://lean-lang.org/doc/reference/latest/Definitions/Recursive-Definitions/),
   e.g. `termination_by n decreasing_by …` after the body), though the
   tactic may call any earlier lemma.
4. **Declaration-level ordering across namespaces** (allow two namespaces
   to import each other when their declarations don't cycle): reworks the
   driver's per-namespace check order and the check cache's per-namespace
   keys for one file move that option 1 already gives. Rejected.

**Recommendation.** Option 1, now, as a documented habit in the proving
guide: "termination lemmas live in a sibling file of the program's
namespace". Option 3 only if Matt wants the proofs in the `Proofs`
namespace itself (D4095).

## 6. Recommendation

Option A for naming `let`s, with `f.withLets` as the kernel-checked tie;
option 1 for termination lemmas. Together they remove both days' proof
copies and leave `Search.sw` all program, with no program change, no
hash change and no new syntax. It rules out nothing later: option C's
tactic, a dot form, effectful and destructuring `let`s, and obligations
proved later can each be added on top.

## 7. Decisions for Matt

- **D4093: let a proof name a `let` inside a definition?**
  `Board.settlePockets.settled board loopTiles known` would mean the value
  of `settlePockets`' `let settled` for those arguments, made by the
  compiler from the checked program (as `f.time` is), with the program and
  its hashes unchanged, and an equation `Board.settlePockets.withLets`
  that the kernel checks ties the parts back to the definition. Day 9's
  `settleRound` and day 4's `shortestPeriod`/`periodFits` copies would go.
  [rec: yes, because it removes the hand-kept copies without touching the
  program or trusting anything new]
- **D4094: what arguments does the name take?** All of the definition's
  parameters, then any lambda or pattern variables in scope that the value
  uses, with earlier `let`s referred to by their own names
  (`Board.settlePockets.settled board loopTiles known`), rather than the
  local-definition rule, which takes only the variables the value uses and
  earlier `let`s as extra arguments (`Board.settlePockets.settled known
  agreed`). [rec: all parameters, because statements then read as "this
  step, for these inputs", and don't change when the program starts using
  another parameter]
- **D4095: termination lemmas in a proof namespace?** Keep them in a
  sibling file of the program's own namespace (possible today; `Search.sw`
  becomes all program), rather than build Rocq-style obligations that a
  later `Proofs` namespace proves, which would let a namespace check, and
  a program run, with its termination still unproved. [rec: sibling file;
  revisit if a case needs the proof to mention later definitions]

## 8. Tickets to file

Order: 1, then 2; 3 any time. Stage 1 is core language (name resolution
and a new kind of derived definition) so Opus (D2506). The AoC days' own
rewrites are the AoC session's work (it does its days itself) and get no
stage here; tell it when stage 2 lands.

1. **Name a `let` from outside: derived `f.x` and `f.withLets`** (Opus,
   75 min). On demand as `ensure_named_times` (`time.rs:293`): resolve `f.x`
   after members, local defs and derived names; walk `f`'s checked term,
   its lifted matches and local defs, and `f.%step`; build `f.x` by D4094's
   rule; build and kernel-check `f.withLets`; the errors in §2's table.
   Tests: new `examples/accept/let-named-outside.sw` (a plain owner, a
   `decreasing` owner, a `{Fail}` owner, a `let` inside a lambda, a local
   def's `let`, a lemma using `withLets`) with its `hash_stability`
   snapshot; rejects for ambiguous, effectful, destructuring and unknown
   with snapshots; run those by name plus `hash_stability` for the new
   example and `examples::accept` cases matching `local-method` and
   `decreasing-unfold`. Docs: `docs/guide/04-functions.md`,
   `docs/syntax.md` "Local definitions", the proving guide.
2. **`did you mean` and hover for let names** (Sonnet, 30 min): the
   unknown-name note lists `f`'s `let`s; hover on `f.x` shows the `let`'s
   source line. Tests: the reject snapshot from stage 1, an LSP hover test
   by name.
3. **Proving guide: termination lemmas in a sibling file** (DeepSeek, 15
   min): one paragraph and an example layout in `docs/proving-guide.md`,
   citing `docs/syntax.md:491`. No tests (docs only).

No existing ticket is replaced; SW-6975 is this note.

## What this note didn't cover

- The AoC session's actual day 9 and day 4 programs at `0cf684a8e`; the
  shapes here follow the brief.
- Dot form for let names, picking among same-named `let`s, effectful and
  destructuring `let`s (deferred, §3).
- Whether `rewrite` reaches a derived name inside another derived name's
  unfolded body (§2, day 4), and the `{Fail}` and `decreasing` term shapes
  (§4): each marked inferred, settled by stage 1's examples.
