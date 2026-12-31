# Calls run by type: one rule for when a call that performs runs

**Status:** draft 1, 31 December 2026. A design note; no compiler change.
Ticket SW-9305 (the test that tries every way to write a call in every
place). The questions for Matt are D4240, D4214, D4266 and D4267 below; nothing
here is built until they are answered.

How claims are marked: **[measured]** I ran it for this note, with the
compiler `a55f382b93` and the programs in section 11; **[table]** measured
by the SW-9305 test on `0acbabd76d`, by the lane that wrote it, not run
again here; **[read]** read in the source at `0acbabd76d`, not run;
**[estimated]** my estimate. Claims about other languages give the page
and a quote.

## For Matt

### The problem

A call that performs something (prints, fails, asks) is meant to run once,
where it is written. Whether it does depends today on how the call is
spelt. These two functions differ only in how the function being called is
named:

```
def byName (u: ()): {Emit Text} Nat :=
  let p := same (whole 3 4)
  Emit.emit "after"
  p + p

def workedOut (u: ()): {Emit Text} Nat :=
  let p := same ((if True then whole 3 else whole 2) 4)
  Emit.emit "after"
  p + p
```

The first prints `call, after` and gives 28. The second prints `after,
call, call`: the call runs late, and twice, with no error and no warning
**[measured]**. The second is not even a bug by today's book: the syntax
reference says that a function "worked out by an expression", in a place
that takes any type, is handed over unrun. Its paragraph on when a call
runs is now about 900 words of cases.

The cause is that the compiler decides "does this call perform?" twice,
by two different methods. First it guesses from the shape of the text,
before it knows the types. Later, for some shapes in some places, it looks
at the type it worked out. Each assumes the other covers what it doesn't.
Nine faults of this kind were mended one at a time in the last week. The
new test, which writes a call 233 ways in 82 places, finds eleven more
groups: 467 combinations that silently run the call late, twice or never,
and 1,586 that are refused although the plain spelling is accepted
**[table]**.

### The change

One rule, for readers and for the compiler:

> **A call that performs runs once, where it is written. To keep it for
> later, wrap it in a function: `() => call`.**

The only exception is a place whose type is *written* as a computation
(`Effect.Comp …`, used in proofs about computations), and statements of
theorems and types, which never run anything.

The compiler would stop guessing from the shape. It works out each
expression's type, as it does anyway, and that type says whether the
expression is a call that performs. One decision, made in one place, from
the fact that matters.

### What it should do

- The 467 silent combinations and the 1,586 refusals go, except one group
  that needs a small library change (composing functions), described
  below **[estimated from reading each group; the test will say]**.
- The long paragraph in the syntax reference becomes the two sentences
  above.
- A permanent internal check becomes possible: "nothing that can perform
  is ever stored in a variable or a list by accident". Today that check
  can't be written, because the rules allow it in several places.
- Three kinds of program would change meaning or be refused. They are
  your decisions, below. I could not count them in our code by searching
  the text (section 9); the first stage of the work is a counter that
  does.

### Questions

**D4240: in a place that takes any type, does a worked-out call run?**
The program above. Today `same (whole 3 4)` runs the call and
`same ((if … then whole 3 else whole 2) 4)` stores it unrun, by a
documented rule.

- (1) It runs, like the call by name. `workedOut` then prints `call,
  after` and gives 28. To store it unrun, write `same (() => …)`.
- (2) Keep today's rule: worked-out calls are stored unrun in such places.
- (3) Refuse it, and ask for a `let` with a type or a `() =>`.

Recommended: (1). It is what Koka and Unison do (section 8), it makes the
two spellings mean the same, and it is the half of the rule that every
other part depends on.

**D4214: a `let` whose call can't run here.** (Asked on 24 December, still
open.) Today a `let` keeps a computation unrun when the enclosing function
doesn't have the ability to run it. That applies only to worked-out calls. In a function without `Fail`:

```
let r := attempt 0                             -- refused: E-ABILITY
let r := (if True then attempt else attempt) 0 -- accepted, kept unrun
```

and if `r` is then never used, the second is dropped with no warning
**[measured]**. The same rule lets a test pass although its call fails
(section 11, `13-test-passes.sw`).

- (1) Both are refused, with the message the first gets today, which
  already says to write the call inside the handler: `Fail.orElse 7
  (() => attempt 0)`.
- (2) Keep the call unrun, by name too, so that the two agree.
- (3) Keep as it is.

Recommended: (1). A reader can't tell from `let r := f x` whether it runs
without knowing the abilities of both sides; an edit far away (adding an
ability to `f`) silently turns a run into a kept value.

**D4266: may a function that performs be given to a generic function
that doesn't say it takes one?**

```
def mapPlain (f: a → b) (xs: List a): List b := …

let ys := mapPlain (whole 3) [1, 2]
Emit.emit "after"
ys.length
```

This is accepted today, prints only `after`, and gives 2: `ys` is a list
of two calls that never ran **[measured]**. No decision by type can catch
it, because the types are, in their way, right: `mapPlain` promised to
perform nothing, and it doesn't.

- (1) Refused where the unrun calls would end up inside data (a list, a
  pair, a field), with a note to give `mapPlain`'s `f` a row: `(f: a →
  {e} b)` and `{e} List b`. Still accepted where the call as a whole *is*
  the computation, as in `apply (whole 3) 4`, which then runs once, there.
- (2) Refused always: a generic function takes a function that performs
  only if its type says so.
- (3) Accepted as today, silently.

Recommended: (1). It is D4186 (an ability belongs to an arrow) applied to
what the compiler works out: `List b` with `b` a computation puts an
ability inside a type. Types written out as `Effect.Comp …` for proofs
are not affected.

---

## 1. What is there now

Checked against the source; the brief's account holds, with these details.

- **The first judge** **[read]**. `may_perform` and `may_perform_at`
  (`crates/elab/src/effects.rs`) answer yes or no from the syntax, the
  types of names in scope and declared types. By grep, 62 call sites in
  six files (54 in `effects.rs`), and about 80 more of the helpers built
  on the answer (`unsure`, `to_run`, `as_plain`, `plain_value`,
  `computed_head` and the rest). It is memoised per declaration
  (`performs_memo`), because asked at every level it was quadratic
  (`docs/proposals/effects-prepass-cost.md`).
- **The second judge** **[read]**. `run_computed_call` takes a term
  elaborated as a plain value; if its type is a computation it runs it,
  *but only if `computed_head` says the first judge could not have judged
  it*. `computed_head` is itself a judgement by shape: an application or a
  pipe whose head is not a name, or is a name or method given more
  arguments than its own type takes. That filter is the gap: a shape that
  the first judge answered "no" for wrongly, and that `computed_head`
  thinks the first judge covered, is neither run nor reported.
- **A third answer exists already, but only after a failure** **[read]**.
  `unsure_at` returns `false` outright in a declaration's first check
  (`Check::First`), so "can't be judged, try it as plain first" is used
  only in the second check, which runs only when the first has failed. A
  silent fault never fails, so it never gets there.
- **Tests** are retried as ones that may fail, chosen by the kind of
  error (`lib.rs`; I saw the sites, I did not read the logic).
- **Computation types.** A row can be written only on a result type:
  `(c: {Emit Text} Nat)` and `let c: {Emit Text} Nat := …` are parse
  errors **[measured]**. The type underneath, `Effect.Comp ops res a`, can
  be written anywhere, and proofs about computations do
  (`examples/accept/effect-pass-computations.sw`,
  `let-computation-unrun.sw`). So "a place of computation type" has two
  sources: one written with `Effect.Comp`, and one the compiler worked out
  by solving a type variable to a computation.

## 2. The rule, and what each exception becomes

**The rule.** An expression whose type is a computation, standing in a
place whose type is not written as a computation, runs there, once, in
the row of the enclosing function, callback or test. An expression whose
type is not a computation is a value and is left exactly as written.

| Today's exception | Under the rule |
|---|---|
| A computation passed to a parameter, `let`, field or result whose type is written as a computation (`run_or_pass`, D1140 (a), SW-8121, SW-9157, SW-9166) | The same, and now it is the rule's own second clause rather than an exception: the place's written type decides. |
| Operands of `=` and branches whose expected type is a computation (D1140 (a)) | The same: the expected type is a computation. In a theorem's statement or a type nothing runs; a call there stands for its computation. That is decided by the kind of place, which the parser knows, not by the call's shape. |
| A place of any type takes a worked-out call unrun but runs a call by name (`docs/syntax.md`, "Blocks") | It runs: D4240. |
| A `let` or a line whose computation can't run in this row keeps or only makes it (D4214) | `E-ABILITY`, as the call by name is today: D4214. |
| The last line of a callback "whose result type only that line would settle" gives the computation unrun | It runs in the callback's row, which that line then settles (`thunked (() => (if … then whole 3 else whole 2) 4)` already does: `call, after` **[measured]**). Where the enclosing function can't perform it, `E-ABILITY`: D4214. |
| Pure calls keep their terms (`plain_value`, SW-981) | A consequence, not a rule: a term whose type is not a computation is never touched. `xs.map f` with a pure `f` has type `List b` once its row is solved empty. |
| The "`Bool` first" rule for tests | A consequence: a test is elaborated once in the row `{Fail, Abort}`. If nothing in it performs, nothing was sequenced and its term is the plain `Bool` it is today. |
| Default arguments are finished by the closing bracket (signature-defaults §6.3) | Unchanged, and no longer in the way: `(stagedOr 3) 4` has type `{Emit Text} Nat` whoever counted the arguments. |

## 3. Can it be decided from the term's type and the expected type alone?

Yes, with a stated default for one kind of place and a mechanism for
parts whose type isn't known yet. Section 4 lists the cases that need
them, with a program each.

### How the compiler would work

Today there are two elaborators: the plain one (`infer`, `check`, giving a
term) and computation mode (`comp_infer`, `comp_check`, giving a
computation in a row). The first judge exists to choose between them
before elaborating, "because computation mode has to know, before
elaborating the head, that the arguments are to be sequenced"
(`effects-prepass-cost.md`, §2).

The design removes the need to know beforehand:

1. **One elaborator, with a place to put what must run first.** Each
   *running scope* (a function body, a callback's body, a branch of an
   `if` or `match`, the right side of `&&` and `||`, a `handle` body, a
   test) owns an ordered list of *slots* and a row. Elaborating an
   expression gives a term and a type, as now.
2. **The decision.** When a term's type is a computation and the place's
   written type is not, the term goes into the scope's next slot, bound
   to a fresh variable, and the variable stands in its place. When the
   scope closes, its filled slots are wrapped round its body as the
   sequencing terms computation mode builds today, in slot order. A scope
   with no filled slot yields its body untouched: a plain value.
3. **A scope that filled a slot is itself a computation**, so an `if`
   with a branch that performs has a computation type, and its parent
   applies the same decision to it. Nothing has to look inside it.
4. **Where the row comes from.** The declared row of the enclosing
   function; for a callback, the row of the arrow it is checked against,
   or a fresh unknown; for a test, `{Fail, Abort}`; for a theorem's
   statement or a type, none, and a slot filled there is an error (or the
   term is the computation itself, where the expected type is one). These
   are the rows computation mode is given today.
5. **No slot outside a row.** Moving a computation into the scope's row
   is `lift`, as now; if the row lacks an ability, that is `E-ABILITY`.

### While a type or a row is unsolved

- **The type is an unknown** (a call of a parameter whose type later
  lines settle; a `match` whose arms wait for its scrutinee's type). The
  compiler *reserves* the slot at that point in the source and puts a
  placeholder in the term. When the type is solved, or at the latest when
  the scope closes and forces what it postponed, the slot is filled (a
  computation) or released (a value, and the placeholder becomes the term
  itself). Order of evaluation is slot order, which is source order,
  whenever the answer arrives. This is "how a place first elaborated as
  pure finds its way back": it was never elaborated as pure, only left
  open.
- **Still unknown when the scope closes.** It is taken as a value, and
  the unknown is marked "not a computation". If something later solves it
  to a computation, that is an error naming both places and asking for a
  type, never a silent choice.
- **The row is an unknown** (`withAny f 4` with `f`'s row not yet
  known). The call's postponed arguments are elaborated before its result
  is compared with anything, so the row is nearly always solved by then.
  The unifier must not solve "`{?e} b` against `b`" by quietly choosing
  the empty row; that comparison waits. A row still unknown at the end is
  defaulted to empty as today, and a later conflict is the existing
  "row was defaulted" error (`rows::explain_defaulted`) **[read]**.

### Cost

Not measured: there is nothing to measure until stage 2 exists. What can
be said **[read, estimated]**:

- **Steps.** Today an expression may be walked by the first judge
  (memoised), elaborated as plain and undone (`as_plain`), elaborated
  again in computation mode, and, after a failure, all of that again in
  the second check. The SW-8056 review measured the doubling: nested
  worked-out calls took 2.99 s at depth 8 and 5.17 s at depth 12
  (`docs/reviews/SW-8056-fixes-review.md`, finding 4). Under the design
  each expression is elaborated once. Slots cost a vector push per call
  that performs and nothing per pure expression.
- **Stack.** The first judge's own recursion (kept shallow by hand for
  WebAssembly, SW-3128) goes. Plain and computation mode become one
  recursion instead of two that call each other. Each stage should
  compare `--timings` steps and the deep-nesting tests before and after.
- **Pure terms and hashes.** An expression that performs nothing fills no
  slot, so its term is the one the plain elaborator gives today, and its
  hash stays. Each stage's requirement: `hash --std` of the two compilers
  differs only in declarations the stage lists, and every moved hash is
  explained.

## 4. What the type alone cannot decide

Each needs the rule to say something more. None needs the call's shape.

1. **A place of any type.** In `same (whole 3 4)`, both "run it, `a` is
   `Nat`" and "pass it, `a` is the computation" type-check. Today the
   compiler picks by shape (`byName` and `workedOut` above). The rule
   needs a default: run. (D4240.)
2. **A part whose type arrives later.**
   `thunked (() => match Some 3 with | Some k => whole k 4 | None => 0)`
   is refused today with `E-ABILITY` **[table, `09-match-waits.sw`]**: the
   arms are checked after the place was taken as pure. Needs the reserved
   slot.
3. **A generic function given a function that performs.**
   `mapPlain (whole 3) [1, 2]` has type `List ({Emit Text} Nat)`, which is
   not a computation, so nothing runs **[measured]**. The type is right
   and the result is still a surprise. Needs D4266, and no decision
   procedure mends it.
4. **A value that holds computations.** After `let p := both (whole 3)
   4`, with `both (f: a → b) (x: a): Pair b b`, the name `p` is a value;
   `let a := p.fst` gives `a` a computation type, and `a + a` runs the
   call twice **[measured]**. By type each mention is a run. It is the
   same hole as 3, and D4266 (1) closes both.
5. **A statement or a type.** `theorem t: bound n = next n` compares
   computations and runs nothing. Decided by the kind of place.
6. **Composition written with the library's `∘`.**
   `(same ∘ whole 3) 4` is refused today **[table, `08-composed.sw`]**.
   By type it would be accepted only by solving `same`'s parameter type
   to a computation, which D4266 (1) and (2) forbid. The mend that fits the
   rule is the library's: `∘` and `>>` take rows, `(g: b → {e} c) (f: a →
   {e} b): a → {e} c`. A std change, small, not part of the compiler work.

## 5. Is the row or the type ever wrong itself?

A decision by type is only as good as the type. Where it can mislead:

- **A type variable solved to a computation** (cases 3 and 4). Silent
  today and silent under a bare "decide by type". This is the one real
  hole, and D4266 is about it.
- **A row defaulted to empty too early.** It then meets a callback that
  performs, and that is an error, not silence **[read]**. It can be a
  wrong refusal, which is why the comparison must wait (section 3).
- **A type that says computation where nothing is performed** (a function
  declared `{Emit Text} Nat` that emits nothing). It "runs", to no
  effect. Harmless; only `W-NO-EFFECT` could be misled.
- **A sealed type or an alias hiding a computation.** An alias (`def
  Thunk: Type := Effect.Comp …`) must be unfolded before deciding, as
  `run_computed_call` does now (`force`). A sealed type is data by its
  author's choice. I did not test either (section 10).

## 6. The alternatives

**(a) Decide by type everywhere**: section 3.

**(b) Keep the first judge; it answers yes, no or don't know; the second
settles don't know.** This is `unsure` made to work in the first check
too. It mends the groups where the first judge can't know (below). Its
weakness is the one we have: a confident, wrong "no" stays silent, and
confidence is still granted shape by shape. The second judge also runs
only in the places someone wired it into, so the list of places stays a
list. And a don't-know costs two elaborations (plain, undone, then as a
computation), which is why it is confined to the second check today.

**(c) Keep things; add an internal check** that reports a computation
dropped, or bound by a `let`, or put into data, where no documented rule
and no row explains it. It mends nothing; it turns silent faults into
refusals with a "report this" message. Cheap, and independent of both
judges: it reads the finished term. Its weakness is its list of excuses:
with today's rules (any-type places, D4214, the callback's last line) it
must excuse exactly the places where most of the silent cells are.

**(d) Recommended: (a), with (c) built first and kept.** The check is
stage 0: with a switch it only counts, which gives the numbers section 9
lacks. After the decisions its excuses shrink to "the place's type is
written as a computation", and it becomes a total invariant on the
elaborated term: *no variable, argument or item has a computation type
that nobody wrote*. Then (a) can't fail silently in the old way, however
its slots are implemented: a computation that isn't run has nowhere
permitted to go.

| Group in `known.txt` | Today | (a) | (b) | (c) |
|---|---|---|---|---|
| documented: a worked-out function, where nothing says the type, is passed as the computation (two paragraphs) | silent by rule | runs, if D4240 (1) | stays | excused |
| SW-9303: a default left out, finished by the brackets | silent | mends | mends, if answered "don't know" | reports |
| a method or field of a receiver whose type comes from its arguments | silent and refused | mends | mends | reports the silent cells |
| a lambda or section called in place, its value dropped | silent | mends | mends | reports |
| the arms of a `match` whose type or scrutinee is worked out later may not perform | refused | mends, with reserved slots | no: the arms are checked later, whatever the first judge said | no |
| a `test` is checked again as one that may fail only after an `E-ABILITY` | silent (tests pass) | mends: one elaboration in the test's row | no | reports |
| an item of a list with a guard | refused | mends (the guard's item is a scope) | partly | no |
| an `if` with a condition that performs, matched with patterns | refused | mends | partly | no |
| a section given an argument that performs, last in a thunk | silent | mends | mends | reports |
| a method or field of a record literal | silent | mends | mends | reports |
| a generic function composed after one that performs | refused | needs std's `∘` with rows (section 4, case 6) | no | no |
| a field of a record that was given no type | silent | mends | mends | reports |
| a `let` of a section that performs | refused | mends | mends | no |

The (a) and (b) columns are from reading each group's programs, not from
a build **[estimated]**. "Partly" means that the first judge's answer is
one of two causes.

**What could go wrong silently.**
(a): slot order, if a postponed part fills its slot in the wrong place;
the table's cells print `argument`, `call` and `after` in order, so it
shows. And section 5's hole, which the stage 0 check covers.
(b): every shape that gets a confident wrong answer; nothing detects it
but the table, which knows only the ways someone thought to write.
(c): whatever its excuses cover.

**How the table tests each.** `known.txt` can only shrink: a listed cell
that does what its place means fails the test. Each stage of (a) deletes
the paragraphs it mends. For (c), the silent cells' expected outcome
changes from "differs" to "refused with the check's code", a new column.
For D4240, the two `documented` paragraphs are deleted and those cells are
held to what their place means, like the rest.

## 7. Stages

Each leaves the compiler working and the table passing with a shorter
`known.txt`. Times are agent time **[estimated]**.

0. **The check, as a counter** (40 min). A switch that prints each
   computation dropped, bound or stored, with its place and which rule
   excuses it. The verifier or Overmind runs it over std, examples, aoc,
   the roguelike and tools/fmt: the counts for D4240, D4214 and D4266.
1. **Drop the shape filter where a row and a term are already in hand**
   (1 h): lines, `let`s, last lines, ends of branches. `run_computed_call`
   stops asking `computed_head`; a term of computation type there runs,
   whatever its spelling. Expected to empty the `let`, line and last-line
   places of the SW-9303, receiver, lambda-dropped, record-literal and
   untyped-record groups.
2. **Slots for value places** (3 to 4 h, Opus; kernel-term review):
   arguments, operands, conditions, scrutinees, items. The first judge is
   still asked, but only compared with the type's answer and counted
   where they differ; it no longer decides.
3. **Reserved slots for postponed parts** (2 to 3 h): arms that wait,
   guarded items, `if` with patterns, a thunk's last line.
4. **Tests in their own row from the start** (1 h); the retry by kind of
   error in `lib.rs` goes.
5. **The decisions** (1 to 2 h): D4240, D4214, D4266 as answered; the check
   becomes an error with only the written-type excuse; `docs/syntax.md`
   "Blocks", the guide and the examples that pin the old rules
   (`discarded-computation-warns.sw`, `line-makes-computation.sw` and
   their neighbours) are rewritten.
6. **Remove the first judge** (2 h): `may_perform` and its family, the
   memo, `unsure`, `as_plain`, and the uses in `left_out.rs`,
   `if_line.rs`, `unavoidable.rs` and `no_effect.rs`, which read the
   elaborated type instead.

**D4267: build it?** Decide by type, in the stages above, with the check
of stage 0 first. Recommended: yes.

Stage 1 is worth doing whatever is decided: it is alternative (b)'s best
part and (a)'s first step.

## 8. Other languages

Looked up for this note, 31 December 2026. None of the four decides by
type whether a call runs. In the two direct-style languages nearest to
Stitchwort, a call always runs and only a function is unrun.

- **Koka.** "an expression between parenthesis is always evaluated before
  a function call, whereas an expression between braces (ah, suspenders!)
  is suspended and may be never evaluated or more than once"; "Anonymous
  functions without any arguments can be shortened further by leaving out
  the `fn` keyword as well and just use braces directly"
  ([tour source](https://raw.githubusercontent.com/koka-lang/koka/master/doc/spec/tour.kk.md)).
  Effects are on arrows; a row is closed or "an open effect ending in an
  effect variable", and "we can always soundly assume more effects"
  ([Leijen, Koka: Programming with Row-polymorphic Effect Types, §2.3, §3.2](https://ar5iv.arxiv.org/html/1406.2061)).
  The inferred row can say too much, never too little: the tour notes
  that a recursive function gets `div` when "the type inference engine is
  currently not powerful enough to prove that this recursive function
  always terminates". Type-directed insertion of thunks or forcing: none
  found in the tour.
- **Unison.** "An expression can appear delayed as `do e` or `'e`, which
  are both the same as `_ -> e` and `() -> e`"; "If `c` is a delayed
  computation, it can be forced with `c()` or `!c`"
  ([delayed computations](https://www.unison-lang.org/docs/language-reference/delayed-computations/)).
  A call where no ability is available is refused: "otherwise the
  typechecker will complain with an ability check failure"
  ([abilities and ability handlers](https://www.unison-lang.org/docs/language-reference/abilities-and-ability-handlers/)):
  D4214 (1) is this. Forcing inserted by the checker, or a warning for a
  thunk dropped as a statement: not found.
- **Effekt.** "we pass values in parentheses (e.g. f(42)) and computations
  in braces" ([tour, computation](https://effekt-lang.org/tour/computation));
  "Converting second-class computations to first-class values always
  needs to be done explicitly by `box`ing them" and unboxing "happens
  automatically" ([tour, captures](https://effekt-lang.org/tour/captures)).
  Effekt used to infer boxing as well ("System C supports automatic
  boxing and unboxing",
  [System C, boxing](https://pl.cs.uni-tuebingen.de/research/systemc/boxing/));
  a change merged in October 2025 was to "completely disable box inference
  and only keep unbox inference"
  ([effekt PR 1090](https://github.com/effekt-lang/effekt/pull/1090)). So
  Effekt keeps "use it, so run it" automatic and made "keep it unrun"
  something you write: the same split as D4240 (1). I did not find their
  stated reasons.
- **Lean's `do`.** Syntax decides: `let x ← e` "is also translated to a
  use of `bind`", `:=` "indicates a pure, rather than monadic, definition"
  ([reference, do-notation syntax](https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Syntax/)).
  A bare statement must be unit: "it is an error if `one` does not have
  type `PUnit`"
  ([Lean.Elab.Do.Basic](https://lean-lang.org/doc/api/Lean/Elab/Do/Basic.html)).
  Types are used only to lift between monads: "When a term of type n β is
  expected, but the provided term has type m α … Lean attempts to insert
  lifts and coercions before reporting an error"
  ([lifting monads](https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Lifting-Monads/)).
  The "do unchained" paper's PDF could not be read by the fetcher; nothing
  here rests on it.
- **Haskell**, for the dropped value: `-Wunused-do-bind` reports
  "expressions occurring in `do` and `mdo` blocks that appear to silently
  throw information away"
  ([GHC user's guide, warnings](https://downloads.haskell.org/ghc/latest/docs/users_guide/using-warnings.html)).

Stitchwort differs from Koka and Unison in one way that matters here: its
kernel has no effects, so the elaborator must build the sequencing itself
and therefore must *know* which expressions perform. "By type" is how it
should find that out. What the reader sees would be Koka's and Unison's
rule.

## 9. Which programs would change meaning

Three kinds, one per question: a worked-out call in a place of any type
(D4240: now runs there, once); a worked-out call kept by a `let`, made by a
line, or ending a callback, because the row can't run it (D4214: now
refused); a computation inside data through a plain generic function
(D4266: now refused). Everything else that changes is a fault today.

**Counts: not established.**

- *std:* the SW-8056 review ran the existing counter
  (`STITCHWORT_COUNT_COMPUTED_CALLS`) over all 283 library files on
  24 December and found no worked-out call that is run
  (`docs/reviews/SW-8056-computed-calls-review.md`, finding 7). That
  counter does not print calls that are *passed* or *kept*, which are the
  ones in question, and the review itself warns that "a count of zero
  doesn't show there are no such calls". std cannot contain a line that
  only makes a computation: such a file doesn't check (`docs/syntax.md`).
- *By text:* I searched the five code bases for a bracketed `if` or
  `match` followed by a word (29 lines in std, 167 in examples, 11 in
  aoc, 0 in the roguelike, 54 in tools/fmt). Of the first 20 I read, none
  was a call of a worked-out function: all were an `if` passed as an
  argument. A worked-out function is also `table.getOr f x`, which no
  pattern finds. Text search can't count this, and I give no number from
  it.
- *examples:* by name and header, three accepted examples pin rules that
  would change: `discarded-computation-warns` (D4240: a worked-out call as
  an item of a list is left unrun), `line-makes-computation` and
  `let-type-runs-computation` (D4214, as `docs/syntax.md` cites them).
  `test-may-fail-after-a-computed-call` pins the test retry that stage 4
  removes. `computed-call-passed-unrun` and `let-computation-unrun` are
  about places written as `Effect.Comp`, and stay. I read the headers of
  four of these and ran none; there may be more among the 1,614.
- *A lane may not run whole-project checks*, so aoc, the roguelike and
  tools/fmt are uncounted. Stage 0's counter gives the real numbers from
  one run of each by the verifier or Overmind.

## 10. D4240, and proofs

**D4240** (open since 26 December; the question above. It was first put as a warning, for a `let` that is never used and whose call
performs; held on `lane/SW-9073-warning`). Its ticket's cases are `ignore
[CALL]` and `ignore (Some CALL)` with a worked-out call: the list holds a
computation that nothing runs. Under D4240 (1) the call runs there, so
those cases no longer exist, and a held computation can only be a written
`() =>`, which an ordinary unused-variable warning covers. What is left
of D4240 is a different question: whether `let n := ask ()`, run for what
it performs and never read, deserves a warning. It runs, visibly, as
written; I would not warn, and would close D4240 with D4240. If D4240 is (2),
D4240 is needed, and should cover D4214's kept computations too.

**Proofs.** Terms change only where a call's running changes: the cells
that are faults, and the three kinds of section 9. A theorem about such a
function was about a term that ran the call twice or never, so its
statement may now need a different proof, or be false; that is the mend
showing. Pure code and code whose calls already run once keep their terms
and hashes (section 3). Proofs that take computations apart use places
written as `Effect.Comp`, which the rule leaves alone.

## 11. What I ran

Compiler `a55f382b93` with its own std, `--no-cache`, one run at a time.
Programs: `/private/tmp/claude-550/s/318779087158/scratchpad/paper-9305/p`
(`a.sw`, `b.sw`, `c.sw`, `t.sw`).

| Program | Did |
|---|---|
| `let p := same (whole 3 4)` … `p + p` | `call, after`, 28 |
| `let p := same ((if True then whole 3 else whole 2) 4)` … `p + p` | `after, call, call`, 28 |
| `let o := Some ((if …) 4)` then `match o with \| Some n => n + n` | `after, call, call`, 28 |
| `let o := Some (whole 3 4)`, the same | `call, after`, 28 |
| `let _ := whole 3 4; let _ := (if …) 4` | `call` once: the second never runs |
| `let n := apply (whole 3) 4` … `n + n`, with `apply (f: a → b) (x: a): b` | `after, call, call`, 28: a call *by name* |
| `let p := both (whole 3) 4; let a := p.fst` … `a + a` | `after, call, call`, 28 |
| `p.fst + p.fst`, the same `p` | refused: `Nat` expected, `{Emit Text} Nat` found |
| `let ys := mapPlain (whole 3) [1, 2]` … `ys.length` | `after`, 2 |
| `let r := attempt 0`, no `Fail` in the row | `E-ABILITY` |
| `let r := (if True then attempt else attempt) 0`, never used | accepted, nothing said: `check --warnings` and `lint` are silent about it |
| `let n := thunked (() => (if …) 4)` … `n + n` | `call, after`, 28 |
| `(c: {Emit Text} Nat)`; `let c: {Emit Text} Nat := …` | `E-PARSE`, both |
| `13-test-passes.sw` of the SW-9305 lane | "if let" and "if line" pass though their call fails |

## 12. Not settled

- The counts of section 9.
- Whether `apply (whole 3) 4` and `p.fst` above are already in the table
  under another title; `ways.txt` has `same (whole 3) 4` under "worked
  out" but no plain generic function that calls its argument.
- How the check tells a computation type that was written from one that
  was worked out, when an alias (`Thunk`) stands between. It needs the
  expected type's origin, which I did not trace.
- Sealed types that hide a computation (section 5).
- The reserved slot's placeholder is an unknown *term*. Code elaborated
  between reserving and deciding may want to compute with it (a later
  line's proof about a pure `let`'s value). Forcing the postponed part at
  that moment is the obvious answer; I did not check how often that
  reorders work the elaborator postpones for a reason.
- Steps and stack: nothing measured (section 3).
