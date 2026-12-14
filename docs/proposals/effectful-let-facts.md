# What an effectful `let` tells the lines below it

**Status:** design note, 13 December 2026 (SW-6885), revised 14 December
(SW-6970). Stages 1 to 3 and 3b are merged (SW-6926, SW-6947, SW-6945):
the fact is in scope, unnamed. Part (c), how a proof gets hold of the
fact, was rewritten on 14 December after Matt turned down the naming
syntax `let x := found: e`; the old recommendation is kept in §4(c) as
superseded. Nothing of the new part (c) is built. Questions for Matt are
in §9: D4087 is answered, D4088 is reframed, D4091 and D4092 are new.

Claims are marked **[source]** (read at `80d0155a7`), **[measured]**
(probes run with the main checkout's release binary, quoted in §2) or
**[cited]** (other systems, from the sources in §10). The 14 December
revision is a paper lane: it ran nothing, so its claims are **[source]**
(read at `381cf09a0`) or **[inferred]**, and each inferred one names the
test that would settle it.

## In plain words

**The problem.** Matt's goal, relayed by the AoC session on 13 December:
"We shouldn't have to make changes to a program to prove things about
it." In a `{Fail}` definition, the line

```
let first := xs.head |> .orFail "empty"
```

tells the lines below nothing about `first`. A proof built later, such as
a record's proof field `isHead: items.head = Some first`, can't use
`xs.head = Some first`, though the program can't reach that line any
other way. So AoC 2026 day 10's `parseRegion` was rewritten from Matt's
`let robots := … |> .orFail "a region has no robots"` into a named
`match` (`match found: … with | None => Fail.fail … | Some robots => …`),
and its checks moved into a pure `Region.of` returning a `Result`. The
same holds for `let Some first := xs.head else Fail.fail "empty"`, which
is already a `match` underneath: it gives no fact either (§2).

**The change.** Two parts, one general and one small:

1. **An effectful function may state what its result satisfies**, as a
   theorem in std's existing vocabulary: `Option.orFail.spec: Effect.Always
   (x => option = Some x) (option.orFail msg)` ("every result `orFail` can
   finish with is the one in the option"). When a `let` (or a statement
   line) runs such a call, the lines below get the fact, `xs.head = Some
   first`, for `auto`, `arithmetic`, goals and any proof that names it.
   Std gives specs to its `orFail`s, `need`, `ensure`, `toNatOrFail` and
   the search results; a program gives specs to its own functions the
   same way. This is option (b) below; it works for any function, not a
   list known to the elaborator.
2. **The fact has no name, and the program never writes one** (revised
   14 December; the first version named it, `let robots := found: e`).
   A proof that needs the fact asks for it where it is used, in one of
   three ways, none of them a mark on the `let`: a lemma takes it as an
   `[auto]` parameter (works today); a record literal leaves the proof
   field out and the field is found (new, §4(c1)); or the word `auto`
   stands where the proof goes (new name for what `byDecision` already
   does, §4(c2)). Goals list the unnamed facts, so they can be seen.

**What it should do.** Day 10's `parseRegion` is back to Matt's `let
robots := … |> .orFail "a region has no robots"` already, with no name
(`aoc/src/Aoc/Year2026/Day10/Day10.sw:28`, commit `36827a7ca`). Every
`.orFail`, `need`, `Result.orFail`, `ensure`,
`toNatOrFail` and `Search.orFail` line in AoC and std gives its fact at
once, with no change to the program. The kernel doesn't change. Programs
that don't use the fact keep their terms and hashes (§6.2).

## 1. Where the fact is lost **[source]**

`comp_check_in`'s `Expr::Let` (`crates/elab/src/effects.rs`, line 3243)
elaborates a `let` whose value performs as a computation and calls
`sequence` (line 3772), which binds the name with `cx.bind(name, ty)`, an
opaque variable, and builds `bind c (first => rest)` (`bind_term`, line
1673: `bind`, `bindD`, `bindIn` or `bindDv` by row). The continuation is
an ordinary function of `first`, so nothing relates `first` to `c`.

Two paths already avoid the opaque variable:

- **A value that performs nothing** (`plain_value`, SW-981): a pure `let`,
  transparent, so `first` *is* its value.
- **A `match` whose scrutinee performs nothing** (`performs_nothing`,
  SW-6871, effects.rs line 3398): checked as a pure `match`, so `match h:
  xs.head` gives `h: xs.head = Some first`.

`xs.head |> .orFail "empty"` performs (`Fail`), so neither applies. The
information is in `orFail`'s body, `match option with | Some x => x |
None => Fail.fail msg` (`std/Fail/Fail.sw`), but a bind's continuation
never sees it.

## 2. Probes **[measured]**

A project in the lane's scratchpad (`p1/`, `stitchwort.yaml` with
`sources: [src]`), each namespace checked alone with `STITCHWORT_JOBS=2
check Probe.X`. Every file starts:

```
import Std (Fail, List, Option)

type Headed = { items: List Nat, first: Nat, isHead: items.head = Some first }
```

**`orFail`: no fact.**

```
def viaOrFail (xs: List Nat): {Fail} Headed :=
  let first := xs.head |> .orFail "empty"
  { items = xs, first = first, isHead = ? }
```

```
[GOAL] Warning: in `viaOrFail`
 8 │   { items = xs, first = first, isHead = ? }
   │                                         ╰── xs: List Nat
   │                                             first: Nat
   │                                             ⊢ xs.head = Some first
```

**`let … else`: no fact either**, the same goal with the same context.

```
def viaLetElse (xs: List Nat): {Fail} Headed :=
  let Some first := xs.head else Fail.fail "empty"
  { items = xs, first = first, isHead = ? }
```

**A named `match`: works** (`checked 1 namespace of p1`).

```
def viaMatch (xs: List Nat): {Fail} Headed :=
  match read: xs.head with
    | None => Fail.fail "empty"
    | Some first => { items = xs, first = first, isHead = read }
```

**`auto` sees named facts, not an unnamed `match`'s.** With `def make (xs:
List Nat) (first: Nat) [auto h: xs.head = Some first]: Headed`, `make xs
first` checks in the arm of `match read: xs.head`, and fails in the arm
of an unnamed `match xs.head` and after `let Some first := xs.head else …`:

```
[E-AUTO-STUCK] Error: can't decide `xs.head = Some first` here
 10 │   make xs first
    │ Note: establish it first, with `if h: … then … else …`
```

So an unnamed `match` binds no equation outside `decreasing` definitions,
unlike an unnamed `if` on a decided proposition, whose fact is bound as
`_` ([early-exit.md](early-exit.md) §2.1). Also seen: a record literal
doesn't fill a missing proof field with `auto` (`E-RECORD-FIELD`, "every
field must be given"), and `auto` isn't a term (`E-UNKNOWN-NAME`), so a
proof field always needs the fact by name or a helper with an `auto`
parameter.

*Correction, 14 December.* The last sentence is true but the helper
already exists, for every proposition: `def byDecision [p: Prop] [auto h:
p]: p := h` (`crates/elab/src/std/Decidable/Decidable.sw:64`). Its value is
whatever an `[auto]` argument of the expected type would be given, and the
first thing `auto` tries is a hypothesis in scope of that type
(`crates/elab/src/auto.rs:6-8`). So `isHead = byDecision` should fill the
field from the unnamed fact today **[inferred from the two definitions;
not run]**. Its name and doc are about closed statements ("reach for it
when the statement has no variables", Decidable.sw:49-56), which is why
nobody reached for it here.

## 3. Which forms should carry a fact

From `git grep` over std and docs/syntax.md **[source]**:

| Form | Defined | Fact the lines below should have |
|---|---|---|
| `o.orFail msg`, `o \|> .orFail msg` | `Option.orFail` (Fail.sw:33), via `Fail.need` | `o = Some x` |
| `Fail.need o msg` | Fail.sw:27. It takes an `Option`, not a condition | `o = Some x` |
| `r.orFail` | `Result.orFail` (Fail.sw:58) | `r = Ok x` |
| `Fail.ensure ok msg`, a statement line | Fail.sw:37, returns `()` | `ok = True` |
| `Fail.require ok msg` | Fail.sw:56, returns `ProofBox (ok = True)` | already has it, by its result; `ensure` with a spec makes it unneeded |
| `t.toNatOrFail`, `t.toIntOrFail` | Fail.sw, end | `t.trim.toNat = Some n` (`toInt`) |
| `search.orFail unreachable gaveUp` | `InfiniteGraph.Search.orFail` (AStar.sw:48) | `search = Found x` |
| `search.orNone gaveUp` | AStar.sw:39 | `match r with Some v => search = Found v \| None => search = Unreachable` |
| `Abort.orFail msg prog` | Fail.sw:111 | none worth stating: it is about `prog` |
| `let p := e else x` | a `match` (docs/syntax.md, "`let … else`") | `e = p`, as `match h: e` gives |
| any effectful call | a program's own | whatever its spec says |

`let p <- e` on `Option` and `Result` is `e.flatMap (p => rest)`, pure, and
proofs go through it with `Option.flatMapEqSome`; it isn't part of this
note.

## 4. The options

### (a) Known combinators become a `match`

Elaborate `let x := o.orFail msg` (also `Fail.need o msg`, `r.orFail`) as
`match _: o with | Some x => rest | None => Fail.fail msg`, the term
day 10 writes by hand. `o` performs nothing, so this is exactly SW-6871's
`performs_nothing` path, and the equation comes for free.

- For: small (one recognised shape in `Expr::Let`, reusing `check_match`);
  no std change; `f.unfold` shows a `match`, which proofs already handle.
- Against: the elaborator has to know std's names and their meaning (a
  list to keep in step with std); `Search.orFail`, `toNatOrFail` and every
  program's own helper are left out, so the next helper someone writes
  brings back the reshaping Matt wants gone; the term no longer calls the
  function written, so hovers and `unfold` show something else; `ensure`
  doesn't fit (it isn't a `match` on a value).

### (b) An effectful function with a spec (recommended)

A **spec** is a theorem saying what every result of a call satisfies, in
std's existing `Effect.Always` (`std/Effect/Always.sw`: `Always property c`
holds when every result `c` can finish with satisfies `property`, whatever
its operations answer):

```
theorem Option.orFail.spec ∀ (option: Option a) (msg: Text):
    Effect.Always (x => option = Some x) (option.orFail msg) :=
  match option with
    | Some x => byComputing
    | None => …   -- `Fail.fail`: a `Call` whose answer is `Empty`
```

(The exact statement form, `Always` over `{Fail}`'s `Comp`, is settled in
stage 1; a friendlier surface, `ensures (x => option = Some x)` in the
signature, could come later and elaborate to the same theorem.)

The elaborator connects it with a **dependent bind**, a std definition
next to `Effect.bind` (`std/core/Effect.sw`), by recursion on the
computation:

```
def Effect.bindAlways (comp: Comp op res a) (holds: Always property comp)
    (next: (x: a) → property x → Comp op res b): Comp op res b
  | Done x, holds, next => next x holds
  | Call o rest, holds, next => Call o (y => bindAlways (rest y) (holds y) next)
```

It type-checks because `Always` computes: on `Done x` it is `property x`,
on `Call o rest` it is `∀ y => Always property (rest y)` **[source:
Always.sw, `alwaysBind` is proved the same way]**. With a `bindIn`/`bindD`
twin for each row kind `bind_term` uses.

It has to live in std core, beside `bind`. **[measured]** The same
definition in a program's own namespace is refused: `[E-PROOF-ONLY]
\`Effect.Comp.Done\` takes a computation apart, so it can only be used in
a proof` (probe `BindAlways.sw`, importing `Std.Effect (Comp, Always)`).
And `bind` is more than a std definition **[source]**: it is a registered
builtin (`Bind = "Effect.bind"`, `crates/core/src/registry.rs:543`), which
the evaluator reads through (`bind (Done v) next` is `next v`,
`crates/core/src/value.rs:7548`), the cost counter treats as plumbing
(`env.rs`, `is_effect_plumbing`), and `tailrec.rs` and `time.rs` know by
name. `bindAlways` needs the same entries, or every `.time`, `unfold` and
`@[tailrec]` through it gets worse than through `bind`.

When `let x := f args` (or a statement line `f args`) runs a call whose
function has a spec, `sequence` binds `x` and the fact `h: property x`
(here `xs.head = Some first`, after the lambda is applied), and builds
`bindAlways c (f.spec args) (x h => rest)` instead of `bind c (x =>
rest)`.

- For: general: any function, std or a program's, gets the same treatment
  by stating a theorem; no list of names in the elaborator; the call stays
  as written, so hovers, goals and `unfold` show `orFail`; `ensure` gets
  `ok = True` and `Fail.require`'s `ProofBox` is no longer needed; a spec
  is also a lemma a proof *about* the function can use (with
  `Effect.alwaysBind`).
- Against: more to build (§8): a std combinator per row kind, a way to
  find a function's spec, and the runtime running `bindAlways` as fast as
  `bind`.

**How a spec is found.** Either by name (`f.spec`, as `f.unfold` and
`f.time` are named) or by an attribute on the theorem (`@[spec] theorem
…`). The name is simpler and needs no syntax; the attribute allows
several specs per function. Recommend the name, with one spec per function
(a conjunction where more is needed); it's an implementation detail and
the orchestrator's call unless Matt wants otherwise.

**A variant, (b2): a universal "can return" fact.** Every effectful `let`
could bind `h: Effect.Returns c x` ("`c` can finish with `x`") with no
spec at all, and a proof would turn it into `o = Some x` with a lemma. But
`Returns (o.orFail msg) x` is stuck on `o`, so the lemma is needed every
time, and the proof has to know its name: it moves the work, it doesn't
remove it. Not recommended as the first step; it could come later for
functions without specs.

### (c) How a proof gets hold of the fact (revised 14 December, SW-6970)

**The problem.** After stage 3 the fact is in scope with no name. Most
proofs never need one: `auto` parameters and `arithmetic` find it. The
first version of this note still proposed a name, `let robots := found:
e`, for the one place a proof *term* is written, a record's proof field.
Matt, 14 December: he is "not super excited about having to change
program code to give it weird annotations so that we can prove stuff
about it". A name on the `let` is such an annotation: it is on the
program's line, and it is there only for a proof.

**What the repo shows since stage 3 [source].** The motivating case no
longer needs the name. Day 10's `parseRegion`
(`aoc/src/Aoc/Year2026/Day10/Day10.sw:26-41`) reads its robots with a
plain `let robots := … |> .orFail "a region has no robots"` (line 28),
and the record's proof fields are lemma calls, `onRobotTiles =
robotsOnRobotTiles tiles robots` (line 38), whose lemma takes the fact
as `[auto read: (tiles.positionsWhere (== Robot)).nonEmpty = Some
robots]` (lines 111-113, 122-124). The `found:` in §7's first sketch was
never written. So the question is narrower than it looked: what does a
program write when the proof wanted *is* the fact, or follows from the
facts by a check, with no lemma in between?

Two real cases of that, both written today with a named `if` only so
the name can go in a record:

- `aoc/src/Aoc/Year2024/Day14/Day14.sw:29-30`: `if widthPositive: width ≠
  0 then if heightPositive: height ≠ 0 then { width, height,
  widthPositive, heightPositive } else Fail.fail usage else Fail.fail
  usage`. The same file has a hand-written constructor that exists only
  to find the two proofs, `def Space.of (width height: Nat) [auto
  widthPositive: width ≠ 0] [auto heightPositive: height ≠ 0]: Space := {
  width, height, widthPositive, heightPositive }` (lines 53-54).
- `aoc/src/Aoc/Year2026/Day08/Day08.sw:25`: `if long: 2 ≤ letters.length
  then { seed = { letters, long }, … } else Fail.fail "the seed needs at
  least two letters"`, for `type Seed = { letters: List Char, long: 2 ≤
  letters.length }` (line 9).

#### The options

Each is judged on the same example, `type Headed = { items: List Nat,
first: Nat, isHead: items.head = Some first }` after `let first := xs.head
|> .orFail "empty"`.

| | Option | The program writes | Mark in program code? | Verdict |
|---|---|---|---|---|
| 1 | The literal finds a proof field left out | `{ items = xs, first }` | none | **recommended (c1)** |
| 2 | Ask for the fact where the proof goes | `{ items = xs, first, isHead = auto }` | none on the `let`; the proof is one word | **recommended (c2)**, for places that aren't a field |
| 3 | Automatic names | `isHead = first.found` | none, but a name nobody declared | no |
| 4 | Proofs outside the program | `{ items = xs, first }` with `Headed` holding no proof, and a theorem beside it | none | a style a program may choose; no language change |
| 5 | Name on the `let` (first version) | `let first := found: xs.head \|> .orFail "empty"`, `isHead = found` | **yes** | superseded |
| 6 | The type marks the field as found | `type Headed = { …, [auto isHead: …] }`, then as 1 | on the type, once | fallback for 1 (D4091) |
| 7 | A default checked where the literal is | `isHead: … := by auto` in the type, then as 1 | on the type, once | no: same as 6 with a second kind of default |
| 8 | `orFail` returns the value with its proof | `let { value = first, proof = found } := …` | **yes**, more than 5 | no |
| 9 | A constructor function with `[auto]` parameters | `Headed.of xs first` | none at the use; a function to write per type | works today; 1 makes it unnecessary |

**1. The literal finds a proof field left out (c1).** *The change:* in
a record literal `{ … }` and a named construction `C { … }`, an
explicit field that is left out, has no default, and whose declared type
is a proposition is asked of `auto`, exactly as an `[auto h: P]`
argument is at a call. Any other field left out is `E-RECORD-FIELD`, as
today.

- *It is one existing mechanism, used once more* **[source]**. The
  literal already does this for an interface's superclass field left
  out: `implicit_arg(cx, Icit::Auto, &ty)` then `solve_now`
  (`crates/elab/src/records.rs:1491-1496`); the proposal adds proof
  fields to that arm, and to the missing-field checks at
  `records.rs:1444-1458` (literal) and `records.rs:864-872` (named
  construction) and the filler passed to `defaults::construct`
  (`records.rs:1475-1482`, `crates/elab/src/defaults.rs:484`). Fields
  are checked in declaration order (`records.rs:1423-1426`), so the
  field's type already has the literal's earlier values in it
  (`records.rs:1487`): the goal is `xs.head = Some first`, not
  `items.head = Some first`.
- *What `auto` does there is what it does for an argument*
  (`crates/elab/src/auto.rs:1-52`) **[source]**: a hypothesis in scope
  of that type, named or not (so a stage 3 fact, an `if`'s, a named
  `match`'s equation); else a decision procedure run at check time;
  else a short fixed list of steps from the facts (the sides of an `∧`,
  what a test `(a != 0 && b != 0) = True` reads as, `arithmetic` within
  a small budget). It never searches the library for a lemma: the only
  lemmas it applies are the two in `FACT_LEMMAS` (`auto.rs:575-579`).
- *Predictability and D2543.* There is one answer or an error: a field
  with a default gets its default (unchanged), a proof field without
  one is looked for, and nothing is tried after that fails. The budgets
  are `auto`'s own, unchanged (`MAX_DEPTH`, `auto.rs:70-77`;
  `MAX_PART_DEPTH`, `MAX_READS`, `AND_SIDES`, `auto.rs:668-673`, `899`);
  running out is the error an `[auto]` argument gives today, never a
  different proof. Which proof is found can't change what the program
  computes, since nothing can branch on a proof.
- *Performance.* The search runs only at a literal that leaves a proof
  field out, and every such literal is an error today
  (`records.rs:1458`). So no program that checks now does any new work,
  and a new one pays what an `[auto]` argument pays.
- *Terms and hashes.* The field holds the term `auto` found: the
  hypothesis's variable, or `d.sound rfl` for a decision (`auto.rs:21-23`).
  No `%default` helper is involved. Where the proof found is a stage 3
  fact, the `let`'s line becomes `Effect.bindAlways` because the body
  now uses the fact (`crates/elab/src/effects.rs:4184-4197`), as with an
  `[auto]` argument today. Every literal that checks today keeps its
  term and hash, since none of them leaves a proof field out.
- *Error messages.* A proof field left out and not found stays
  `E-RECORD-FIELD`, so a forgotten field reads as it does today, with the
  reason added (the obligation carries a note for this,
  `Obligation::note`, `auto.rs:103-106`):

  ```
  [E-RECORD-FIELD] Error: this `Headed` is missing `isHead`
   8 │   { items = xs, first }
     │   ╰── a proof field left out is looked for among the facts here,
     │       and `xs.head = Some first` isn't one of them
     │ Note: give it (`isHead = …`), or establish it above this line
  ```

  Where the proposition is decided false, the message is `auto`'s
  (`E-AUTO-FALSE`, `auto.rs:385-401`) with the field named: "`0 ≠ 0` is
  false, so `widthPositive` can't be filled". That is a better message
  than the program gets today, where the literal `{ width = 0, … }` can't
  be written at all without a proof term.
- *Soundness.* None at stake: the search makes a term, the literal is
  an ordinary constructor application (`records.rs:1506`), and the
  kernel checks it. An abstract type is still refused outside its
  module (`check_abstract`, `records.rs:1434`).
- *Formatters.* No syntax, so neither formatter changes, and
  `tools/fmt` accepts exactly what it did (D3688). This is the main
  practical difference from option 5, which added a form `tools/fmt`
  would have had to refuse (§6.4).
- *What it rules out.* "Every field must be given" stops being a
  purely syntactic rule: whether `{ items = xs, first }` checks depends
  on the facts in scope. Patterns are unchanged: without `..` they name
  every field.
- *Lean* **[cited]** has this, but marked on the type: a structure
  field's default may be a tactic, `ev: value.length > 0 := by decide`,
  and "if a tactic is specified as the default argument, then it is run
  at elaboration time to construct the argument's value" (Lean
  reference, "Inductive Types"). That it runs at each instance that
  omits the field, not once at the declaration, is from a Zulip example,
  **[recalled]** otherwise.

**2. Ask for the fact where the proof goes (c2).** A field is not the
only place: `Set.sizePopMin candidates candidate others found`
(`aoc/src/Aoc/Year2024/Day23/Day23.sw:96`) passes an equation to a lemma
whose premise is explicit. *The change:* none to the language. A proof
term of known type can already be "whatever `auto` finds": `byDecision`
(§2, correction). The proposal is a std name that says so, `auto`, with
the same definition, documented as "the proof an `[auto]` parameter
would be given here", so `Set.sizePopMin candidates candidate others
auto` and `isHead = auto`. `auto` is not a reserved word (the parser
reads it as an ordinary lower-case name, `crates/syntax/src/parser.rs:4301`),
so a std definition can carry it **[inferred; the lane checks the binder
`[auto h: P]` still parses with the name in scope]**. To say which fact,
the existing ascription does it: `(auto: xs.head = Some first)`. That is
Lean's `‹t›`, "a shorthand for `show t by assumption`" **[cited:
`Init/Tactics.lean`, the `assumption` tactic's doc]**, without new
brackets. Errors are `auto`'s, at the word. Terms: the fact's variable,
as if it had been named.

**3. Automatic names: no.** `first.found` or `first.spec` reads as a
field or method of `first` (dot notation), names something no line
declares, and has nothing to hang on for a statement line (`Fail.ensure
(n != 0) "zero"` binds no variable). Option 2 does the same job with a
word that says what happens.

**4. Proofs outside the program.** `Region` could hold only `tiles` and
`robots`, with `theorem parseRegionsSpec: Effect.Always (regions => ∀
(region ∈ regions) => region.WellFormed) (parseRegions input)` beside
it, as Lean's `mvcgen` proofs sit beside a `do` block (§5). Stage 3
makes this compose: with that spec, `let regions := IO.readAll() |>
parseRegions` in `main` gives the lines below the fact, unnamed. What it
costs is that every function relying on the invariant takes it as a
premise instead of reading it off the record. Both styles work once (c1)
is in; which one a program uses is its author's call (for day 10, the
AoC session's), not a language decision.

**5. The name on the `let`: superseded.** See (c0) below.

**6 and 7. The type says which fields are found.** `[auto isHead: …]`
as a field, or a default `:= by auto` checked at each literal instead
of once at the declaration (today's defaults are checked at the
declaration, for every value of the earlier fields: docs/syntax.md,
"Field defaults", and `defaults.rs:8-16`). Either keeps "every field
must be given" exact for unmarked fields, at the price of new
declaration syntax (both formatters, and a `tools/fmt` slice decision
for type declarations), a second kind of field or default to explain,
and a mark that says nothing a reader can't see: a field whose type is
a proposition is a proof. A type's `auto` parameter must also be an
interface today (`E-DATA-AUTO`, `crates/elab/src/data_auto.rs:28-39`), so
6 is a new form, not an existing one extended. Recommended only if Matt
wants the opt-in (D4091).

**8. `orFail` returns the value with its proof: no.** A subset type,
`{ x: a | option = Some x }`, is `Fail.require`'s `ProofBox` shape
(`std/Fail/Fail.sw:54-55`) with a value added, and it is opened with a
pattern, `let { value = first, proof = found } := …`: more program text
changed for the proof than option 5. Making the value usable without
opening it needs coercions from a subset type to its base, a large
language feature. Stage 3's spec is the same information, "what the
result satisfies", stated beside the function without changing its
type.

**9. A constructor function** such as `Space.of` works today and stays
legal; (c1) removes the reason to write one.

#### What (c1) and (c2) do to the three cases **[inferred; none run]**

Day 14 of 2024, with `Space.of` deleted:

```
    | [] => { width = 101, height = 103 }
    | [widthText, heightText] =>
      let width := widthText.toNat |> .getOrElse 0
      let height := heightText.toNat |> .getOrElse 0
      Fail.ensure (width != 0 && height != 0) usage
      { width, height }
```

`ensure`'s spec gives `(width != 0 && height != 0) = True`, and reading
that as `width ≠ 0 ∧ height ≠ 0` and taking a side is the example in
`auto`'s own header (`auto.rs:36-41`). The first arm's proofs are
decided (`101 ≠ 0`).

Day 8 of 2026:

```
  let letters := seed.toList
  Fail.ensure (letters.length >= 2) "the seed needs at least two letters"
  { seed = { letters }, first = start - 1, length }
```

This needs the test `(letters.length >= 2) = True` read as `2 ≤
letters.length`; the readings exist (`crates/elab/src/reads.rs`), but
this one wasn't traced, so it is the first thing stage 4a's test should
show.

Day 10 does **not** get shorter from (c1): its three proof fields each
need a lemma (`robotsOnRobotTiles`, `robotsOwnTiles`, `robotsApart`),
and `auto` doesn't look for lemmas. That is the honest limit of the
orchestrator's pick: it removes proofs that are facts or checks, not
proofs that are arguments. Day 10's remaining mark is `match found:
robots.find reachesAnother` (line 33), a pure `match` named so `found`
can be passed to `robotsApart` (line 40); that goes with (c3).

#### (c3) An unnamed `match` and `let … else` give `auto` their equation

§2 measured that `auto` sees a named `match`'s equation and not an
unnamed one's, nor `let … else`'s. With no names anywhere else, that is
the last place a program writes one for a proof. *The change:* in the
arm of an unnamed `match`, and below a `let p := e else x`, the equation
`e = p` is in scope unnamed for `auto`, `arithmetic` and omitted fields,
as an unnamed `if`'s fact is; where nothing uses it the term is today's
(the rule of §6.2). Part of this exists **[source]**:
match-refinement.md S1 re-checks an unnamed `match`'s arms with the
scrutinee named `%tested` when something in an arm noted that it wanted
the equation (`matching::with_hidden_equation`,
`crates/elab/src/matching.rs:2775`; `Ctx::note_equation_wanted`,
`crates/elab/src/check.rs:2661`). Three things note it today: a proof
comparison (`check.rs:2647`), a closer retried on the refined goal,
which covers `byDecision` and `byComputing` (`check.rs:2704`), and
`arithmetic` (`crates/elab/src/omega.rs:258`, SW-6914, merged
14 December; `examples/accept/match-arithmetic-hidden-equation.sw`). §2's
probe, an `[auto]` argument of a call in the arm, failed on 13 December
and nothing read here says it has been covered since; `let … else` has
no retry at all. So the gap is those two **[inferred; the lane's first
step is to re-run §2's two probes]**. `auto`'s obligations are solved at
the end of the declaration (`auto.rs:3-5`), after the arm is left, so the
lane may need to bind the equation up front and drop it when unused, as
`sequence` does for a spec's fact (`effects.rs:4184-4197`), rather than
retry **[medium confidence, the lane decides]**. Then day 10's
arm is `match robots.find reachesAnother with`, with `robotsApart`
taking `[auto found: …]`.

#### What stays as it is

- `if h: c`, `match h: e` and `let { proof = h } := Fail.require …` keep
  working and aren't hinted away: a name is still right when a proof
  uses the fact several times or a reader is helped by it. They stop
  being *needed* to fill a field.
- `Fail.require` loses its reason to exist once `ensure`'s fact reaches
  everything `require`'s did (§3); removing it is a later std sweep.
- An `if` line with no `else` ([early-exit.md](early-exit.md) §5.3)
  leaves unnamed facts in the same way, so (c1) and (c2) read them with
  nothing more to build.
- **Goals must list unnamed facts (D4089).** With no names, a goal is
  the only place a reader can see what `auto` has to work with; today
  it hides them (`examples/goals/let-spec-fact-goal.sw`; early-exit.md
  §7.7). D4089 was a nicety in the first version and is a requirement
  of this one.

#### (c0) The first version: naming the fact (superseded 14 December)

Superseded because (1) it marks program code for a proof's sake, which
is what Matt's goal rules out; (2) since stage 3 the case it was written
for, day 10, doesn't use it; (3) the two things a name was for, filling
a proof field and passing the fact to a lemma, are done by (c1) and (c2)
with no syntax, so `tools/fmt` has nothing new to refuse. Kept for the
record:

Existing spellings that bind a proof **[source: docs/syntax.md]**:
`match h: e with`, `if h: c then`, `let h: P := proof` (an annotation:
`let h: robots := …` already means "`h` of type `robots`", so it's
taken), `let { proof = h } := Fail.require …`.

Candidates:

1. **`let robots := found: e`**, the name before the value, as `match
   found: e` puts it before the scrutinee. It reads "call the fact about
   this value `found`". After `:=` a bare `name:` isn't valid today
   (an ascription needs brackets, `(e: T)`), so the parse is free.
   `let Some first := found: xs.head else …` names `let … else`'s
   equation the same way. Recommended on 13 December; superseded.
2. `let robots (found) := e`: looks like a parameter list, which a local
   function's `let` would also look like.
3. `let robots := e with found`: `with` already ends a `match` and a
   `handle`'s head; a trailing name is easy to miss.
4. Nothing: unnamed only, for `auto` and `arithmetic`. Judged "not
   enough: a record's proof field needs the proof by name (§2)" on
   13 December. That was wrong: `byDecision` fills it (§2, correction).

Unnamed, the fact is bound as `_`, as an unnamed `if`'s is
([early-exit.md](early-exit.md) §2.1), and `auto`, `arithmetic` and `cases`
read it. Goals don't list an unnamed `if` fact today (early-exit.md,
probe `H.sw`); they should list these, as `_: xs.head = Some first`, since
a fact nobody can see is one nobody uses.

**`let … else`'s equation.** It is a `match` underneath, so it needs no
spec, only that its equation be bound, unnamed. Now (c3) above.

## 5. How Lean does it **[cited]**

- `let some x ← e | alt` in a `do` block (`doLetElse` in
  `src/Lean/Parser/Do.lean`) desugars to `e >>= fun | some x => rest | _
  => alt` (Lean reference, "Sequential Computations"). The alternative is a
  default pattern-match arm; no equation is bound and the syntax has no
  place for a name. Same as Stitchwort's `let … else` today.
- `if h : c then … else …` works in `do` (`doIfProp`: `optional
  (binderIdent >> " : ") >> termParser`), and `match h : e with` too
  (`doMatch` takes `matchDiscr`s, "either `h : tm` or `tm`"; the reference
  states `h : e = p` for the term form). So a Lean user who needs the fact
  writes the `match h :` by hand, which is what day 10 does.
- For proofs *about* a monadic program, Lean has `mvcgen` (`Std.Do`):
  Hoare triples per statement and spec lemmas that discharge them
  (reference, "The mvcgen tactic"). That is outside the program, like
  Stitchwort's `Effect.Always` lemmas; it doesn't put a fact in scope
  inside the program, which is what a proof field needs.

So inside `do` Lean names the fact with `match h :`, and has no (a) or (b).
For the two parts of the revised (c), Lean has both, cited in §4(c): a
structure field whose default is a tactic, and `‹t›` for "the hypothesis
that says `t`".
(b) is closer to the program logics of Why3 or Dafny, where a callee's
`ensures` clause is assumed after the call; not re-checked here, so
**[recalled]**.

## 6. Interactions

### 6.1 Soundness and the kernel

No kernel rule changes, and `docs/core.md`'s rules don't. `bindAlways`
is an ordinary std core definition by structural recursion on `Comp`,
checked by the kernel; registering it as a builtin beside `Bind`
(`crates/core/src/registry.rs`) pins it by hash and lets the evaluator read
through it, as for `bind`, which is `crates/core` code next to the kernel
and so gets an Opus review (D2364) though it accepts nothing new; the spec is an ordinary theorem; the fact the continuation gets is
`bindAlways`'s argument, so no proof is assumed. A wrong spec can't be
stated, since the kernel checks it. The runtime erases the proof argument
as it erases any proof parameter. (a) and (c) produce `match`es the
kernel already checks.

### 6.2 Terms and hashes

Elaborate with the fact in scope; if nothing below used it, emit the plain
`bind`, as `f.unfold` drops a `match`'s equation that only decrease proofs
used (docs/syntax.md, "A `match` gives its equation"). Then every program
that checks today keeps its terms and hashes, and only programs that use
a fact get `bindAlways`. (Migration cost doesn't count either way, D2303;
this is for readable `unfold`s and goals, not for hashes.) A proof about a
function that uses a fact steps over `bindAlways` with a lemma
`Effect.alwaysBindAlways`, the twin of `alwaysBind`, and with
`bindAlwaysDone` (`bindAlways (Done x) h k = k x h`, by computing).

### 6.3 SW-6871's `performs_nothing` path

Separate and unchanged: a `match` whose scrutinee performs nothing is
pure. For `o.orFail msg`, `o` performs nothing but the call performs, so
the spec path applies; the fact is about `o` as written, because
`comp_app` leaves a pure argument as its term. Where the argument itself
performs (`(ask()).orFail msg`), the argument is bound first and the fact
is about that variable, which is all that can honestly be said.

In the empty row, `in_place` runs a computation where it stands and binds
its value transparently; a spec isn't needed there.

### 6.4 Formatters

Options (b), (c1), (c2) and (c3) have no syntax, so neither formatter
changes and `tools/fmt` accepts exactly the files it did (D3688). The
superseded name, `let x := found: e`, was syntax that `tools/fmt` would
have refused, as it refuses `let … else` and `if` lines (D4065).

### 6.5 Hints (revised 14 December)

The first version's hints pointed at the named forms and are dropped
with them. In their place, once (c1) to (c3) are in:

- a `match h: o with | None => Fail.fail m | Some x => rest` (either arm
  order) whose `h` is used only where `auto` would find it, in an
  `[auto]` argument or a field's value, is pointed at `let x := o.orFail
  m`: the hint that undoes the reshaping this note started from;
- a `let { proof = h } := Fail.require c m` whose `h` is used only that
  way is pointed at `Fail.ensure c m`.

No hint asks for a proof field to be left out where the program gives
it by name: `{ width, height, widthPositive, heightPositive }` is fine
as written. Swept across aoc/std/rogue/tools/fmt as hints are.

### 6.6 Record updates

`{ space | width = 5 }` is refused today when a kept field's type
mentions a replaced one: "updating `width` needs `widthPositive` updated
too" (`E-RECORD-UPDATE`, `records.rs:1547`). Under (c1)'s rule the
natural reading is that a kept *proof* field whose type mentions a
replaced field is looked for again, for the new value, and the update is
refused only when that fails. It is the same rule in one more place and
a separate, later lane (stage 4e).

## 7. What it does to day 10 (revised 14 December)

Stage 3 already did the part this note was written for: line 28 is
Matt's `let robots := … |> .orFail "a region has no robots"`, with no
name (§4(c), "What the repo shows"). The first version's sketch here,
`let robots := found: …` with `found` passed on, is superseded and was
never written.

With (c3), the last name goes too **[inferred; not built]**:

```
def parseRegion (section: Text): {Fail} Region :=
  let tiles := section |> parseGridWith […]
  let robots := tiles.positionsWhere (== Robot) |> .nonEmpty |> .orFail "a region has no robots"
  let graph := tiles.graph (.isOpen)
  def reachesAnother (robot: Position): Bool := …
  match robots.find reachesAnother with
    | Some robot => Fail.fail "the robot at ${robot} can reach another robot"
    | None => {
      tiles,
      robots,
      onRobotTiles = robotsOnRobotTiles tiles robots,
      ownTiles = robotsOwnTiles tiles robots,
      apart = robotsApart graph robots reachesAnother (_ => byComputing)
    }
```

against today's `match found: …` and `… (_ => byComputing) found`
(`Day10.sw:33`, `40`), with `robotsApart`'s premise (`Day10.sw:94-97`)
made an `[auto found: …]` parameter. The three proof fields stay: each
is a lemma applied, which is the proof, not a mark on the program.
Whether day 10, day 14 of 2024 or day 8 of 2026 change is the AoC
session's call.

## 8. Stages and size **[estimated, agent time]**

Stages 1 to 3 and 3b are merged (SW-6926, SW-6947, SW-6945, and the std
stages before them). The first version's stage 4 (naming syntax,
SW-6927) and stage 5 (hints at the named forms, SW-6928) are replaced by
the lanes in "Tickets to file" below.

Option (a) alone would have been about 45 minutes, for a narrower result.

## 9. Questions for Matt

**D4087 (answered yes, 14 December):** specs, option (b).

**D4088, reframed. The orchestrator should replace its text with:**

- *Title:* A fact from a `let` has no name; proofs ask for it where they
  are used.
- *The problem:* after `let first := xs.head |> .orFail "empty"`, the
  fact `xs.head = Some first` is in scope without a name. The first
  proposal named it on the `let` (`let first := found: …`), a mark on
  program code that is there only for a proof.
- *The change:* no naming syntax. A proof reaches the fact in one of
  three ways, none on the `let`: a lemma's `[auto]` parameter (works
  today; day 10 does this), a record's proof field left out (D4091), or
  the word `auto` where a proof goes (D4092).
- *What it should do:* no program line changes shape or gains a mark to
  be proved about; both formatters and `tools/fmt` are untouched.
  **[estimated; (c1) to (c3) not built]**
- *Options:* (1) no naming syntax, as above **[rec]**; (2) the name on
  the `let`, `let first := found: e`, as first proposed; (3) the type
  marks the fields that are found (see D4091's second option).
- **[rec: (1). Since stage 3, day 10's `parseRegion` already reads as
  Matt wrote it with no name, and the two jobs a name had are done
  without syntax.]**

**D4089 (open, unchanged in wording): should goals list unnamed facts?**
[rec: yes, and it now matters more: with no names, a goal is the only
place the facts `auto` can use are visible. Answer it with D4088.]

**D4091: May a record literal leave out a proof field, and have it
found?**

- *The problem:* a record with a proof field needs a proof term for it,
  so programs name a fact only to put the name in the record (`if
  widthPositive: width ≠ 0 then … { width, height, widthPositive,
  heightPositive }`), or write a constructor function whose only job is
  to find the proofs (`Space.of`).
- *The change:* in `{ … }` and `C { … }`, a field that is left out, has
  no default and whose type is a proposition is found as an `[auto]`
  argument is: a fact in scope, a check that can be run, or a short step
  from the facts. Not found is still "missing `isHead`", with the reason.
- *What it should do:* `{ width, height }` after `Fail.ensure (width != 0
  && height != 0) usage`; `Space.of` and constructors like it aren't
  needed. No literal that checks today changes. It does not shorten
  records whose proofs need a lemma (day 10's). **[estimated]**
- *Options:* (1) every proof field may be left out **[rec]**; (2) only
  fields the type marks, `[auto isHead: …]`: keeps "every field must be
  given" exact for the rest, costs declaration syntax in both
  formatters; (3) no: `isHead = auto` (D4092) is written each time.
- **[rec: (1). The field's type already says it is a proof, an omitted
  field is an error today so nothing changes meaning, and a forgotten
  field keeps today's error.]**

**D4092: Is the proof term that asks for a fact spelled `auto`?**

- *The problem:* `byDecision` already means "whatever an `[auto]`
  parameter would be given", but its name and doc say "run a checker on
  a closed statement", so `isHead = byDecision` reads wrongly and nobody
  finds it.
- *The change:* std gets `auto`, the same definition, documented for
  facts in scope; `byDecision` stays for closed statements.
- *What it should do:* `Set.sizePopMin candidates candidate others auto`
  where a lemma's premise is explicit; `(auto: xs.head = Some first)` to
  say which fact.
- *Options:* (1) `auto` **[rec]**: the word the `[auto h: P]` parameter
  and the `E-AUTO-…` messages already use; (2) another name (`known`,
  `fromFacts`); (3) no new name, document `byDecision` for this.
- **[rec: (1).]**

**Calls I made** (reversible, the orchestrator's to overrule):

- (c1) applies to a record literal and a named construction `C { … }`.
  A positional constructor call and the named-argument form (`Square
  (side := 2)`) stay as they are, and can follow if wanted.
- "A proof field" is decided from the field's declared type (its sort is
  the propositions'), not from a literal's values, so a field `x: a` is
  never looked for, whatever `a` is.
- An instance literal is a record literal, so a law left out is looked
  for too; a forgotten law keeps `E-RECORD-FIELD` with the reason added.
- Not found keeps the code `E-RECORD-FIELD`; decided false is
  `E-AUTO-FALSE` naming the field.
- (c3) is included as a stage rather than a D question: it extends
  match-refinement.md S1's hidden equation to `auto`, with terms kept
  where unused.
- No hint pushes programs towards leaving proof fields out (§6.5).

## 10. Sources

- Lean reference, "`do`-Notation: Syntax" (sequential computations,
  control structures), version 4.35.0:
  https://lean-lang.org/doc/reference/4.35.0/Functors___-Monads-and--do--Notation/Syntax/
- Lean source, `src/Lean/Parser/Do.lean` (`doLetElse`, `doIfProp`,
  `doMatch`), master at `428a4cc36f11` (20 November 2026):
  https://github.com/leanprover/lean4/blob/master/src/Lean/Parser/Do.lean
- Lean reference, "The `mvcgen` tactic", 4.32.2:
  https://lean-lang.org/doc/reference/4.32.2/The--mvcgen--tactic/Overview/
- Lean source, `src/Init/Tactics.lean`, the `assumption` tactic's doc
  ("the `‹t›` term notation, which is a shorthand for `show t by
  assumption`"), master, read 14 December 2026:
  https://raw.githubusercontent.com/leanprover/lean4/master/src/Init/Tactics.lean
- Lean reference, "Inductive Types" (structure fields' default values;
  "if a tactic is specified as the default argument, then it is run at
  elaboration time"), latest, read 14 December 2026:
  https://lean-lang.org/doc/reference/latest/The-Type-System/Inductive-Types/
- Lean Zulip, "structure default for proof fields" (the `ev:
  value.length > 0 := by decide` example; a community thread, not the
  reference):
  https://leanprover-community.github.io/archive/stream/113489-new-members/topic/structure.20default.20for.20proof.20fields.html
- Stitchwort: `crates/elab/src/effects.rs` (`Expr::Let`, `sequence`,
  `bind_term`, `performs_nothing`), `crates/elab/src/let_facts.rs`,
  `crates/elab/src/records.rs` (`literal`), `crates/elab/src/defaults.rs`,
  `crates/elab/src/auto.rs`, `crates/elab/src/data_auto.rs`,
  `crates/elab/src/matching.rs` (`with_hidden_equation`),
  `crates/elab/src/std/Fail/Fail.sw`,
  `crates/elab/src/std/Decidable/Decidable.sw` (`byDecision`),
  `crates/elab/src/std/Effect/Always.sw`, `crates/elab/src/std/core/Effect.sw`,
  `crates/elab/src/std/InfiniteGraph/AStar.sw`, docs/syntax.md ("`let …
  else`", "`Fail` and `Result`", "Field defaults", "Facts from an
  effectful `let`: specs"), `aoc/src/Aoc/Year2026/Day10/Day10.sw`,
  `aoc/src/Aoc/Year2024/Day14/Day14.sw`, `aoc/src/Aoc/Year2026/Day08/Day08.sw`,
  [early-exit.md](early-exit.md), [match-refinement.md](match-refinement.md).

## 11. Tickets to file

In order. Each lane runs only the named tests, one command at a time.

| | Lane | Model | Time | Waits on | Targeted tests |
|---|---|---|---|---|---|
| 4a | **Done (SW-6927, 14 December):** `records::find_left_out_proof`; both §4(c1) cases from the AoC days check (day 8's `>=` reading included); the law left out is `CommutativeRing.ofNatZero`. **SW-6927 becomes this.** A proof field left out of `{ … }` or `C { … }` is found as an `[auto]` argument is (§4(c1)); `E-RECORD-FIELD` with the reason when it isn't; docs/syntax.md ("Records", "Field defaults: what may be left out", "Facts from an effectful `let`"), the guide's records page. No formatter work: say so in the report | Opus (record elaboration, makes terms) | 45 min | D4088, D4091 | new `examples/accept/record-proof-field-found.sw` (after an `orFail` `let`, after `ensure` with `&&` and with `>=`, in an `if`'s branch, a closed check, a named construction) and `examples/reject/record-proof-field-not-found.sw`, `…-false.sw`; by name: `field-defaults`, `let-spec-facts`, and the `E-RECORD-FIELD` tests in `crates/driver/tests/elaboration/ctor_fields.rs`; the hash of a literal that gives every field is unchanged |
| 4b | **Done (SW-6974, 14 Dec).** Std `auto`, the term (§4(c2)); `byDecision`'s doc points at it; docs/syntax.md and the guide | Sonnet | 20 min | D4092 | `check --std` of `Decidable/Decidable.sw`; a new accept example using `auto` as an argument, as a field and with an ascription; one existing `[auto h: P]` example by name, to show the binder still parses |
| 4c | An unnamed `match`'s arm and the lines below `let … else` have the equation for `auto`, `arithmetic` and omitted fields; the term is today's where it is unused (§4(c3)); docs/syntax.md ("`let … else`", "A `match` gives its equation") | Opus (`match` elaboration) | 45 to 60 min | nothing | by name: `let-else`, `let-else-same-term` (hash unchanged), `let-else-refines`, the hidden-equation examples (`match-lemma-hidden-equation`, `match-arithmetic-hidden-equation`, `match-unnamed-transports-proofs`); new accept with `[auto]` after each form; §2's `E-AUTO-STUCK` probes now pass |
| 4d | Goals list unnamed facts, `_: xs.head = Some first`, for a spec's, an unnamed `if`'s and 4c's | Sonnet | 30 min | D4089 | `examples/goals/let-spec-fact-goal.sw` re-recorded; one `if` goal example and the `goal_index` snapshot entries for them, by name |
| 4e | A record update looks again for a kept proof field whose type mentions a replaced field (§6.6) | Sonnet | 30 to 45 min | 4a | new accept and reject examples; the `E-RECORD-UPDATE` examples by name |
| 5 | **Done (SW-6928, 14 Dec): `L-MATCH-OR-FAIL`, `L-REQUIRE-ENSURE`; each is noted only when the checker elaborates the rewritten form against the same goal and it checks; no quick fix; the sweep's firings fixed.** The two hints of §6.5; the firings fixed in aoc/std/rogue/tools/fmt (the sweep's whole-project runs are the verifier's or Overmind's) | Sonnet | 30 to 45 min | 4a, 4b, 4c | `lints::` tests for the two new codes by name; the day or namespace each fix touches |

4a and 4c are independent and can run together; 4b beside either. For
the AoC session, not a ticket here: day 14 of 2024 (`Space.of`, the two
named `if`s), day 8 of 2026 (`long`) and day 10 of 2026 (`found`) are
where these show.

## 12. What the 14 December revision didn't do

- It ran nothing. Three claims rest on reading: that `byDecision`
  returns a stage 3 fact today; that `(letters.length >= 2) = True` is
  read as `2 ≤ letters.length`; that a std definition can be named
  `auto` beside the `[auto h: P]` binder. Stages 4a and 4b test each
  first.
- It didn't read the decisions page; D4088's and D4089's current wording
  is taken from this file and the board.
- It didn't design the type-marked field (options 6 and 7) beyond what
  D4091 needs, or the subset-type route (option 8).
- It didn't check `games/rogue` for cases; the two extra cases are from
  `aoc/`.
- Dafny, F* and Liquid Haskell, where a callee's postcondition or a
  refinement fills such proofs by a solver, weren't looked up.
