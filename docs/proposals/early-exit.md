# An `if` with no `else` as a line of a block: carry on, or leave

**Status:** design note, 12 December 2026 (SW-6679), second draft. The
first draft proposed that `if c then e` with no `else` always ends the
block with `e`. Matt read it and asked for the usual reading instead: "the
natural reading of `if` without `else` is ... you would then
unconditionally carry on", with the early exit, and its fact for the lines
below, kept where the branch fails. This draft works that out. Nothing is
built. Questions for Matt are D4061 to D4066 (§10); none of the first
draft's was answered, so the numbers start again.

Claims are marked **[source]** (read at `8ec3b47f3` and `618ba0140`),
**[measured]** (the release binary built from those commits, on probe
files in the lane's scratchpad; the programs are quoted) or **[docs]**
(other languages, from the page cited). Anything else is my reasoning.

## 1. In plain words

**The problem.** A function that checks a few things before its real work
has to nest that work inside the `else` of every check. 2026 day 9's
`settlePockets` (`aoc/src/Aoc/Year2026/Day09/Day09.sw:247`) has two such
checks and a `match` used as a third, and its last line sits four levels in:

```
def Board.settlePockets (board: Board) (total: Nat) (known: Map Position Shape) (rounds: Nat):
    {Fail} Map Position Shape :=
  match rounds with
    | Zero => Fail.fail "the pockets didn't settle"
    | Succ rest =>
      let open := board.unobstructedPositions.filter (∉ known)
      if open.isEmpty then known
      else
        let openSet := open.toSet
        …
        if agreed.isEmpty then Fail.fail "no pocket could be settled"
        else board.settlePockets total (known.union agreed.toMap) rest
```

**The change.** A line of a block may be an `if` with no `else`. It reads
as it does in most languages: if the condition holds, do the branch; then
carry on with the lines below.

```
if verbose then IO.print "details"
IO.print "summary"                        -- printed either way
```

When the branch can never come back (it fails, aborts, or is otherwise
of the empty type), "carry on" can only happen when the condition was
false. The compiler notices this and gives the lines below that fact:

```
if rounds == 0 then Fail.fail "the pockets didn't settle"
…
board.settlePockets total (known.union agreed.toMap) (rounds - 1)   -- knows `rounds ≠ 0`
```

Such a line is compiled as today's `if c then e else <the lines below>`,
the same term with the same hash, so `decreasing` and `auto` see exactly
what they see in an `else` branch now.

**What it should do.** Checks that fail are written flat, and the lines
after them know the check passed. Conditional steps (`if verbose then
IO.print …`) get the spelling people expect, where today they need `else
()`. An exit that gives a value (`if open.isEmpty then known`) is not
covered: it keeps its `else` (§5.7, D4063). `settlePockets` goes from four
levels to two (§5.8). Nothing that parses today changes meaning: an `if`
without `else` is `E-PARSE` today (measured, §2.2).

## 2. What exists today

### 2.1 The nested form already carries the facts

**[measured]** This checks (`A.sw`):

```
def countdown (rounds: Nat) (acc: Nat): {Fail} Nat
    decreasing rounds
:=
  if rounds == 0 then Fail.fail "ran out"
  else
    let next := acc + 1
    if next > 10 then next
    else countdown (rounds - 1) next
```

So the AoC session's first finding holds: the facts are there, only the
flatness is missing. Where they come from **[source]** (`check_if_in`,
crates/elab/src/check.rs:10371):

| condition | `then` knows | `else` knows |
|---|---|---|
| a decided proposition, `if i >= xs.length`, `if n ≠ 0` | `_: P` | `_: ¬P` |
| named, `if h: P` | `h: P` | `h: ¬P` |
| a `Bool`, `if xs.isEmpty`, in a `decreasing` definition | `_: c = True` | `_: ¬(c = True)` |
| a `Bool` anywhere else | nothing | nothing |
| `if a && b` on decided sides | `_: a ∧ b` | its negation |

The unnamed facts are bound as `_`, which `auto`, `arithmetic` and `cases`
read. **[measured]** They pass through `let`s: `if xs.length <= i then 0
else (let j := i; xs.getLt j)` checks (`G.sw`). **[measured]** A goal `?`
in such an `else` doesn't list the unnamed fact (`H.sw`: after `if i >=
xs.length then 0 else ?` the goal shows `xs`, `i` and `⊢ Nat` only); a
named one is listed, `h: ¬xs.isEmpty`.

A plain `Bool` test outside a `decreasing` definition gives its branches
nothing. To get a fact there, name it (`if h: xs.isEmpty`). This note keeps
that rule as it is; a check (§5.2) inherits it.

### 2.2 An `if` without `else` is a parse error everywhere

**[measured]** In a block (`B.sw`, the flat `countdown`): "expected `else`,
but the line starting with `let` (in column 3) is at or left of the
enclosing block's column (3), so it starts a new statement". The same for
an effectful one (`D.sw`): `if loud then IO.print "HI"` followed by
`IO.print "done"` is `E-PARSE`. **[source]** `if_expr`
(crates/syntax/src/parser.rs:3451) always expects `else`; the guide says
"`if` is an expression with both branches required"
(docs/guide/02-values-and-definitions.md:64). So Stitchwort has no
conditional statement today: running something only when a condition
holds is `if loud then IO.print "HI" else ()` (**[measured]**, `F.sw`).
The only `if` without `else` is the list item `[a, if c => x, b]`, which
uses `=>`, not `then` (docs/syntax.md, "List items").

### 2.3 A library guard

**[measured]** The second finding holds as stated: `def require (ok: Bool)
(msg: Text): {Fail} ok = True` is `E-UNIVERSE`, "an effectful function's
result must be a type of data" (`C.sw`).

**[measured]** But it is one wrapper away from working. A proof inside a
one-constructor data type is data, and std has one, `ProofBox`
(crates/elab/src/std/Quot/Quot.sw:20). With a local copy of it, this
checks today, flat, with `auto` finding the proof for `decreasing` (`I.sw`):

```
type Holds (p: Prop) = | Proved (proof: p)

def require (ok: Bool) (msg: Text): {Fail} Holds (ok = True) :=
  if h: ok = True then Proved h else Fail.fail msg

def countdown (rounds: Nat) (acc: Nat): {Fail} Nat
    decreasing rounds
:=
  let Proved positive := require (rounds != 0) "ran out"
  countdown (rounds - 1) (acc + 1)
```

Bound without the pattern (`let held := require …`) the proof stays in its
box and the call is `E-DECREASING`. `Fail.ensure (rounds != 0) "ran out"`,
which returns `()`, gives the lines after it nothing: `E-DECREASING` too
(`E.sw`).

This route covers only exits that fail (the function can't return the
block's value, so `if open.isEmpty then known` has no library form), it
costs a name and a pattern per check, and its term is a call and a `match`,
not the `if`, so a proof about the function steps through `require`. It
is worth having in std whatever is decided here (§11), but it isn't what
was asked for.

### 2.4 Related forms that already leave a block early

- `let p <- e` in a block that gives an `Option`, a `Result` or another
  monad: the rest of the block is `flatMap`'s callback (docs/syntax.md,
  "`let p <- e`"). It exits on `None` or `Err` only, and gives no fact.
- `Fail.need option msg` and `.orFail`: fail on `None`, as a value.
- `let Some x := o` is `E-LET-REFUTABLE`, "use `match` to say what happens
  otherwise" (**[measured]**, `F.sw`).

## 3. The earlier notes

- **pattern-guards.md** (D2371) made `| p if c => e` mean "the arm knows
  `c`, the arms below know `not c`, by the rule of an `if`", compiled
  through `check_if`. This note applies the same rule one level up, to
  an `if` line whose branch can't return: the branch knows `c`, the lines
  below know `¬c`, by the rule of an `if`. I agree with that note throughout and reuse its fact
  forms; nothing here changes guards.
- **guard-refinement.md** (D3701) made a guard in a *proof's* `match`
  refine the goal. It doesn't touch `if`: `check_proof_if` still gives
  facts and refines nothing. An `if` line in a proof (§5.5) is therefore
  today's `if h: … then … else …`, a split that adds a hypothesis, Lean's
  `by_cases`. Whether a proof's `if` should refine as a guard now does is
  a separate question, as open for the nested form as for the `if` line; I
  don't raise it here.
- **decision-match-refines-bool-if.md** is about which term an `if` on a
  proposition compiles to and whether a later `match` finds it. Since a
  check is elaborated by the calls the nested `if` is (§5.2), everything
  that note settled (the term, `unused_proof_if`, the branch
  equations) applies unchanged.
- **stuck-blockers.md** is about stale stuck values in the unifier. I
  found nothing in it that bears on this.

## 4. Candidates

### 4.1 Other languages

- **Swift, `guard c else { … }`.** "The `else` clause of a `guard`
  statement is required, and must either call a function with the `Never`
  return type or transfer program control outside the guard statement's
  enclosing scope", and names bound in the condition "can be used for the
  rest of the guard statement's enclosing scope" **[docs]** (The Swift
  Programming Language, "Statements", "Guard Statement",
  https://docs.swift.org/swift-book/documentation/the-swift-programming-language/statements/#Guard-Statement;
  quoted from its source,
  https://github.com/swiftlang/swift-book/blob/main/TSPL.docc/ReferenceManual/Statements.md).
  The condition is what must hold afterwards, written positively.
- **Rust, `let PAT = e else { … }`.** "If the pattern does not match …
  the `else` block is executed. The `else` block must always diverge
  (evaluate to the never type)"; the initialiser may not be a lazy boolean
  expression or end with `}` **[docs]** (The Rust Reference, "let
  statements", https://doc.rust-lang.org/reference/statements.html#let-statements).
- **Kotlin, smart casts.** "The compiler is even smart enough to know that
  a cast is safe if a negative check leads to a return", with `if (data
  !is String) return` followed by `data.length` **[docs]**
  (https://kotlinlang.org/docs/typecasts.html#smart-casts). This is Matt's
  shape with an explicit `return`: an ordinary `if` whose branch leaves,
  after which the compiler knows the negation.
- **Lean 4 `do` blocks.** "`return e` inside of a `do` block makes the
  surrounding block evaluate to `pure e`, skipping any further
  statements", translated through `ExceptT`; an `if` may omit its `else`,
  and "omitting an `else` branch is equivalent to using `pure ()` as the
  contents of the branch"; a `let` pattern with `←` takes a fallback, `let
  some x ← e? | fallback`, "translated to default pattern matches"
  **[docs]** (Lean reference, "Syntax" under "Functors, Monads and
  `do`-Notation",
  https://lean-lang.org/doc/reference/latest/Functors___-Monads-and--do--Notation/Syntax/).
  The `if` there accepts a name (`if h : c then`), but the page doesn't say
  whether `h: ¬c` is in scope for the statements after an `if h : c then
  return e`; not checked further.
- **F#.** "If there is no explicit `else` branch, the overall type is
  `unit`, and the type of the `then` branch must also be `unit`"
  **[docs]**
  (https://learn.microsoft.com/en-us/dotnet/fsharp/language-reference/conditional-expressions-if-then-else).
- **Gleam, `use`.** "All the code below the `use` becomes an anonymous
  function" passed as the last argument of the call on the right
  **[docs]** (https://tour.gleam.run/advanced-features/use/). Its library
  guard is written with it. This is the library route of §2.3 with sugar
  for the callback.

Two things stand out, and the revised design follows both. In the two
languages that have an `if` without `else` as a plain statement (Lean's
`do`, F#), it means "do this only when the condition holds, then carry
on", and the branch is a unit. And every construct that leaves early
makes the leaving visible in the branch itself (`return`, a `Never`
call, a diverging `else`): Swift and Rust check that the branch can't
fall through, and Kotlin gives the code after `if (…) return` the
negation because the branch can't fall through. Stitchwort has no jumps,
but it has the same test: a branch of the empty type can't fall through.

### 4.2 The table

| | A. the line `if c then e`: carry on, or leave when `e` can't return | A0. first draft: always leave with `e` | B. `guard c else e` | C. `if c then return e` | D. `let p := e else x` | E. library, `let Proved h := Fail.require c msg` |
|---|---|---|---|---|---|---|
| `if verbose then IO.print "…"` then more lines | runs both | stops after the first: the trap | n/a | n/a | n/a | n/a |
| Failing check, flat | yes | yes | yes | yes | for a pattern | yes |
| Exits with a value, flat | no: keeps `else` | yes | yes | yes | yes | no |
| Fact below | after a branch that can't return: what `else` knows today (§2.1) | as A | the condition as written | as A | the pattern's names | the proof, by name |
| Term | a failing check: the nested `if`'s, same hash; a step: `if c then e else ()` then the rest | the nested `if`'s | the nested `if`'s with branches swapped | as A0 | the two-arm `match`'s | a call and a `match` |
| New keyword | none | none | `guard`: appears as a word in 125 `.sw` files today (names and comments), and `let guard <- …` is docs/syntax.md's own example | none new, but `return` already names a handler's `| return x => …` clause | none | none |
| Decided by | the branch's type | syntax | syntax | syntax | syntax | n/a |
| Parses today | no (`E-PARSE`) | no | no | no | no (`E-PARSE`) | yes |

### 4.3 Why not the others as the main form

**A0, always leave.** Matt's objection: it reads against every language
that has the form, and in a block that gives `()` both readings
type-check, so `if verbose then IO.print "details"` followed by the
summary would silently skip the summary.

**B, `guard`.** It reads well for failing checks, but it takes a common
name as a keyword and its term isn't the `if` the user would otherwise
write. A gives failing checks the same facts up to a negation that `auto`
and `arithmetic` already handle (§2.1).

**C, `return`.** `return` says "the function's result", and anything
built by nesting can only end the block: in a `match` arm, a lambda's
body or a `let`'s value block it ends that block, not the function. Lean
pays for a true `return` with an `ExceptT` translation of the whole `do`
block, which would change every term it touched. The word also already
names a handler's `| return x => …` clause.

**E, the library.** Kept as a std addition (§11): it can't return a
value, and its term isn't the `if`.

**D, `let … else`** is not a rival: it is the same idea for patterns, with
the `else` written, and §6 keeps it as a second step.

## 5. The recommended design: A

### 5.1 Syntax

```
line    ::= … | ifLine
ifLine  ::= "if" (lower ":")? expr "then" expr        -- no `else`; not the block's last line
```

An `if` that is itself a line of a block (a definition's body, a `match`
arm, a lambda's body, a `let`'s value block, a branch written as a block, a
`handle` clause), has lines after it, and has no `else` before the next
line at the block's column, is an **`if` line**. The parser's rule is
local: after the `then` branch, an `else` (on the line, or starting a
later line indented at least as far as the `if`'s line, as today)
continues the `if`; a line at the block's column that doesn't start with
`else` makes it an `if` line. Everywhere else an `if` needs its `else`,
as now: as the block's last line, as a `let`'s value on one line, as an
argument, inside brackets, after another `if`'s `then` or `else`. Those
stay `E-PARSE`, with a note saying where the form without `else` is
allowed. The branch may be a block, indented under the `if`. On one line,
`;` belongs to the branch, as today (**[measured]**: `if n == 0 then
IO.print "a"; 1 else 2` parses with `IO.print "a"; 1` as the branch,
`J.sw`).

### 5.2 The two readings, and how one is chosen

For an `if` line `if c then e` followed by the lines `rest`, in a block
of type `T`:

1. **A step.** `(if c then e else ()); rest`. `e` is a `()`. This is the
   reading unless 2 applies.
2. **A check.** If `e` can't return, the line is `if c then e else rest`,
   with `e` at type `T`: the nested form, term for term.

**"Can't return" is decided by type: `e` fits `Empty`.** The elaborator
checks `e` against `Empty`, std's type with no values
(crates/elab/src/std/Abort/Abort.sw:16), with the block's abilities
allowed; whatever that trial did is undone. If it succeeds without
solving any unknown that existed before the branch, the line is a check.

Why this is sound: a computation of type `{…} Empty` that returned would
return a value of `Empty`, and there is none. A handler can't make it
return either. **[source]** The operations that stop a computation all
return `Empty`: `Fail.stop: Text → {Fail} Empty`, `Abort.stop: () →
{Abort} Empty`, `Each.stop: () → {Each} Empty`, and their docs say why:
"no handler can resume the computation: there's no value to resume it
with" (Fail.sw:18). **[measured]** An operation can't be polymorphic in
its result (`any: [a: Type] → () → {Ask} a` is `E-ABILITY`, `P.sw`), so
"gives any type" always comes from `Empty.absurd` on one of these, or
from `Void.absurd` on an impossible hypothesis, through however many
definitions.

What fits `Empty` **[measured]** (`K.sw`, `R.sw`; each as a definition
with result `Empty`):

| fits | doesn't |
|---|---|
| `Fail.fail "x"`, `Abort.abort()`, `Each.each []` | `Fail.ensure c "x"`: "expected `Empty`, but this has type `()`" |
| `Fail.stop "x"` (its type is `Empty`) | `Fail.need o "z"` with `o: Option Nat`: it has type `Nat` |
| `Void.absurd h` | a number, a `()`, `IO.print "x"` |
| a user's `def giveUp [t: Type] (msg: Text): {Fail} t` | |
| a block that ends in one: `IO.print "bye"` then `Fail.fail "x"` | |
| an `if` or `match` whose every branch fits | |
| `Fail.need None "z"`, `(Fail.toOption (() => Fail.fail "x")).orFail "y"` | |

So the test isn't a list of blessed functions and isn't "does the block
have `Fail` in its row": it is the type the branch has. `Fail.ensure`
performs `Fail` and is a step; a user's own never-returning helper is a
check with no annotation.

The condition "without solving any unknown that existed before the
branch" keeps the trial from deciding things by itself: in `x => (if c
then x; …)` with `x`'s type not yet known, checking `x` against `Empty`
would succeed by making `x` an `Empty`. That doesn't count; the line is a
step and `x` is a `()`. A branch that is just `?` is read as a step (its
goal is `()`), so an unfinished line doesn't hide the lines below from
the goal display.

**Which type `e` gets in a check.** After the trial is undone, `e` is
elaborated again against `T`, as the `then` branch of `check_if` with
`rest` as the `else`: the same calls the nested form makes, so the same
term. `Fail.fail "…"` gets its type argument as `T`, not `Empty`. Where
`e`'s own type is `Empty` and nothing else (`Fail.stop "x"`, a helper
declared `{Fail} Empty`), `e` doesn't check against `T`
(**[measured]**: `if c then Fail.stop "x" else 3` is `E-TYPE-MISMATCH`,
`N.sw`), and the line is `if c then Empty.absurd e else rest`, the term
of that nested form.

**Why the check reading is safe to choose silently.** With `e` unable to
return, `(if c then e else ()); rest` and `if c then e else rest` run the
same operations in the same order and give the same value: when `c`
holds neither reaches `rest`. So a user who meant "a step" and wrote a
branch that fails gets what they meant. The only differences are the term
(and so the hash and the generated equations, which are the nested
form's) and the extra fact below, which can't make anything fail. There
is nothing to warn about.

### 5.3 Facts in scope

Below a **check**: §2.1's table, with "`else` knows" read as "the lines
below know".

- `if rounds == 0 then Fail.fail "…"` in a `decreasing` definition: the
  lines below have `_: ¬((rounds == 0) = True)`, from which `auto` proves
  `rounds - 1 < rounds` (**[measured]** on the nested form, §2.1).
- `if i >= xs.length then Fail.fail "…"`: below, `_: ¬(i >= xs.length)`;
  `xs.getLt i` checks (**[measured]** nested, `G.sw`).
- `if h: xs.isEmpty then Abort.abort()`: below, `h: ¬xs.isEmpty`, by name.
- A plain `Bool` test outside `decreasing`, unnamed: nothing, as today.

Below a **step**: nothing. The lines below run whether or not `c` held.
In `if h: c then e`, `h: c` is in scope in `e` only; using `h` below is
`E-UNKNOWN-NAME`, with a note (§5.6).

Several checks nest in order, so the last line of the block knows every
one of them passed.

### 5.4 Effects and handlers

- **Any ability.** A step's branch may perform what the block may:
  `if changed then State.put next`, `if keep then Emit.emit x`, `if
  verbose then IO.print …`. Nothing is special about `IO`. The condition
  runs first, once; one that performs operations must be a `Bool`, as
  today.
- **`Fail`, `Abort`, `Each`.** Their stopping calls fit `Empty`, so they
  make checks. `Fail.ensure c msg` and `Each.require ok` return `()`: as a
  line of their own they stay what they are, and give no fact (§2.3).
- **Handlers.** A check's branch performs its operation; the handler
  around the block sees it as it sees any `Fail.fail`. A step is a step.
  No handler sees the `if` line itself.
- **`let p <- e` blocks.** In a block that gives an `Option`, `if n == 0
  then None` is neither reading: `None` is not a `()` and doesn't fit
  `Empty`. It is a value exit (§5.7) and keeps its `else`. A step or a
  check works in such a block as anywhere, and the rest, with its `<-`
  lines, follows.
- **`@[tailrec]`, `@[time]`, equations, `byWalking`.** A check is the
  nested `if`, so all of these see what they see today. A step is the
  two-branch `if` with `else ()` followed by the rest; the rest's last
  line is still in tail position.

### 5.5 Proofs

In a theorem there is no "do this, then carry on": a line of a proof
block that isn't a `let` or a local theorem has nothing to do. And a
branch that proves the goal has finished that case as surely as a branch
that fails has finished the block. So where the block's type is a
proposition (the test `check_if_with` already makes, `proof_expected`,
check.rs:9945), an `if` line is always the case split:

```
theorem t ∀ (n: Nat): n = 0 ∨ n > 0 :=
  if h: n = 0 then Inl h
  Inr arithmetic
```

is `if h: n = 0 then Inl h else Inr arithmetic`, which checks today
(**[measured]**, `H.sw`); the lines below have `h: n ≠ 0`. A branch that
closes its case by contradiction is the same thing: `if h: n = 0 then
(contra h).impossible` (**[measured]** nested, `R.sw`). It adds the
hypothesis and doesn't refine the goal, as any proof `if` today (§3).

This is the one place the rule isn't "by the branch's type", and it is
Matt's call (D4062). The alternative, to allow in proofs only branches
that prove `Void`, would refuse the theorem above for no gain: there is
no other reading to protect.

### 5.6 Error messages

- **The branch returns something that isn't `()`** (`if open.isEmpty then
  known`): `E-TYPE-MISMATCH` at the branch, "expected `()`, but this has
  type `Map Position Shape`", with the note: "an `if` without `else` does
  its branch and carries on, so the branch is a `()`. To end the block
  with this value, give the `if` an `else` and put the lines below under
  it." Where the value is being dropped on purpose (an effectful call
  that returns a count), the note's second half says `let _ := …`.
  **[measured]** A plain line's value is dropped today without an error
  (a pure one gets `W-NO-EFFECT`, "this line does nothing", `Q.sw`); an
  `if` line can't follow that, since its other branch is `()`.
- **A fact is missing below a step.** When `auto`, `E-DECREASING` or
  `E-UNKNOWN-NAME` (for `h`) fails on a line below an `if` line that was
  read as a step, a note: "the `if` on line N carries on after its
  branch, so `¬c` isn't known here; it would be if the branch couldn't
  return (`Fail.fail`, `Abort.abort`)". This is the message a user meets
  when they write `if rounds == 0 then Fail.ensure False "…"`, or change
  a failing branch into a logging one.
- **The last line of a block, or an `if` that isn't a line:** `E-PARSE`
  "expected `else`", as today, with a note saying where the form without
  `else` is allowed.
- **A step that does nothing** (`if done then ()`): `W-NO-EFFECT`, as for
  any line that performs nothing, with a note that an `if` without `else`
  doesn't end the block.
- **Hover** on the `if` of an `if` line says which reading it has: "does
  the branch, then carries on" or "the branch can't return: the lines
  below know `¬c`".
- **`L-IF-NAME-UNUSED`** fires on `if h: c then e` whose `h` nothing
  uses, as on the nested form.

### 5.7 Exits that give a value

`if open.isEmpty then known` followed by more lines is an error under
this design (§5.6). The ways to write it:

- **Keep the `else`**, as today. One level of nesting per value exit.
- **`let p := e else x`** (§6) where the exit is a pattern failing to
  match.
- A marked flat form, if Matt wants one (D4063). The candidates I see are
  a `return` marker (§4.3 says why not) and letting an `else` at the end
  of the `if`'s line take the rest of the block as its branch:

  ```
  if open.isEmpty then known else
  let openSet := open.toSet
  …
  ```

  That keeps the `else` visible and is the nested form with its
  indentation waived, so the term and facts need no new rule. But
  **[measured]** an `else` at the end of a line already means something:
  the one next line at the block's column is its branch and the lines
  after that are the block's (`O.sw`: the line after is checked as the
  `else` branch, the one after that as a new line). So it would change a
  layout rule, and a dangling `else` is easy to miss.

My recommendation is to keep `else` for value exits and see how much
nesting is left once checks are flat; in `settlePockets` it is one level.

### 5.8 Before and after

Before: §1. After, with `if` lines only:

```
def Board.settlePockets (board: Board) (total: Nat) (known: Map Position Shape) (rounds: Nat):
    {Fail} Map Position Shape
    decreasing rounds
:=
  if rounds == 0 then Fail.fail "the pockets didn't settle"
  let open := board.unobstructedPositions.filter (∉ known)
  if open.isEmpty then known
  else
    let openSet := open.toSet
    …
    if agreed.isEmpty then Fail.fail "no pocket could be settled"
    board.settlePockets total (known.union agreed.toMap) (rounds - 1)
```

The first and last checks are flat; `rounds - 1 < rounds` comes from the
first. The value exit keeps its `else`. With §6 as well, the first line
is `let Succ rest := rounds else Fail.fail "the pockets didn't settle"`,
the recursion stays structural on `rest`, and `decreasing` isn't needed.

A bounds check that leaves a proof for the lines below, and a step:

```
def Row.at (row: Row) (column: Nat): {Fail, IO} Tile :=
  if column >= row.tiles.length then Fail.fail "column ${column} is off the row"
  if column == 0 then IO.print "at the edge"
  row.tiles.getLt column
```

## 6. A second step: `let p := e else x`

`let Some x := o` is refused today and tells the user to write a `match`,
which is the nesting this note is about. The same flattening for patterns:

```
let p := e else x
rest
```

means `match e with | p => rest | _ => x`: the term of that `match`,
written with the pattern's arm first. Here the `else` is written, so
there is one reading and `x` may be a value: like an `else` branch it is
the block's value when the pattern doesn't match. The rest gets the
pattern's names, and in a proof the `match` refines the goal as any
`match` does. `e` runs once, before either. Without `else`, a pattern
that doesn't cover its type stays `E-LET-REFUTABLE`, whose note gains "or
add `else`". A `let … else` whose pattern does cover the type warns that
the `else` can't happen. As in Rust, the value before `else` may not be
an unbracketed `if` (its own `else` would be misread). `let p <- e else
x` is not proposed.

It is separate from the `if` line in the parser, the elaborator and the
formatters, and can be decided and built on its own (D4064).

## 7. Risks

### 7.1 One spelling, two readings, chosen by a type

Whether the lines below an `if` line know `¬c` depends on the branch's
type, which the line doesn't show: `if stuck then giveUp "…"` is a check
if `giveUp` gives any type and a step if it gives `()`. What runs is the
same either way (§5.2), so the cost is only in the facts: a reader can't
tell from the line whether the fact is there, and an edit to the branch
(or to a helper's result type) can remove it and break a line further
down. The mitigations are the note on the failing line (§5.6) and the
hover. I think this is acceptable because the failure is loud, local and
explained, and because the common branches (`Fail.fail`, `Abort.abort`)
are recognisable on sight. It is the price of having both readings under
one spelling.

### 7.2 The reading is no longer known to the parser

The first draft's form was sugar the lowering could remove before
elaboration. This one can't be: the reading needs the branch's type. So
the tree after parsing has a new node, and everything that walks an
`Expr::If` before or beside elaboration has to handle it: lints, name
resolution and automatic implicits, `match` lifting, the ability
inference in effects.rs, navigation, and the equation generator
(crates/elab/src/equations.rs:361 reads `Expr::If` to make
`f.eq.ifTrue`), which needs the reading the elaborator chose. About 35
places mention `Expr::If` in crates/elab **[source]**. This is the main
cost of the build and the main place for bugs; it is why stage 1 is
Opus's and twice the first draft's size.

### 7.3 The trial

Deciding the reading elaborates the branch twice in a check (once
against `Empty`, undone, then for real). The elaborator already tries and
undoes (an `if`'s condition as a `Bool`, then as a proposition), but the
trial must leave nothing behind: no diagnostics, lint facts, hovers or
probe steps. Branches are short, so the time is small.

### 7.4 Value exits stay nested

The request's second example isn't met (§5.7). If that turns out to be
most of the nesting people meet, D4063 comes back.

### 7.5 A forgotten `else`

Today a missing `else` is caught by the parser. With `if` lines, on any
line but the last it becomes a step or a check. A step needs a `()`
branch, so forgetting the `else` of a value `if` is still an error, now
`E-TYPE-MISMATCH` with §5.6's note; only an `if` between two `()`
branches can lose its `else` silently, and then the next line runs in
both cases, which is what the text says.

### 7.6 "Block", not "function"

A check ends its block: in a lambda, that element's computation; in a
`match` arm, that arm's. Since the branch can't return, the difference
from "ends the function" can only be seen through a handler placed
between the two, where it is what the handler's scope already means.

### 7.7 Unseen facts

The lines below a check rely on a fact that no `else` marks and that a
goal doesn't list (§2.1). Part of the finding in §11.

## 8. The formatters

**Rust formatter (crates/fmt).** **[source]** It prints the parser's tree
and never sees types, so both readings print the same way; `if_`
(printer/rules.rs:2235) requires `then` and `else` children and reports
anything else as unexpected. The `if` line needs a rule: `if c then e` on
one line when it fits, else the branch indented two under the `if`, never
an `else`; the lines after it are the block's lines as for any statement.
It must never join an `if` line and the next line into an `if … else`,
nor split an `else` off: that would change the meaning of a step, and the
AST equivalence check (crates/syntax/src/equivalence.rs) compares the two
node kinds as different. Giving the `if` line its own node kind in the
tree (not an `If` node with a child missing) keeps every reader of `If`
nodes that assumes an `else` correct. **[measured]** Today `stitchwort
fmt` refuses a file with one, since it doesn't parse.

**Self-hosted formatter (tools/fmt).** **[source]** Its parser reads an
`if` by expecting `then` and then `else`
(`tools/fmt/src/Syntax/FollowsFormsBinders.sw:504-506`), so a file with
an `if` line fails to read and is refused: the required behaviour for a
construct outside the proved slices (D3688, D3704), with no change to
`tools/fmt` and no theorem touched. I read this from the source; the lane
confirms it with a refusal test. Until the construct is moved into a
slice, `tools/fmt` refuses any file that uses it, which is the state of
`let p <-` (D3688) and of guarded list items (D3959). Moving it in means
a new line form in the slice's grammar, the printing rule above mirrored,
and the proofs extended (same program, idempotence); the formatter's
"same program" is about the tree, so the two readings don't enter its
proofs. That is scope, and Matt's (D4065).

The same holds for `let … else` (§6): a rule in the Rust formatter,
refusal in `tools/fmt`.

## 9. Stages

1. **Parser, tree, elaborator** (Opus: syntax and elaboration are core,
   D2506). The `if`-line node; the trial against `Empty` and the two
   elaborations of §5.2; the proof rule of §5.5 if D4062 is yes; the
   reading recorded for the equation generator and the walkers of §7.2;
   the messages of §5.6. Tests: the flat `countdown` of §2.2 (accept); a
   hash test that a check and its nested form are one term, and that a
   step and its `else ()` form are one term; each row of §5.2's table as
   a line; the outer-unknown case; the facts of §5.3; a step in `IO`,
   `State` and `Emit`; the proof of §5.5; the value-exit and missing-fact
   notes and the `E-PARSE` cases (reject). About 90 min.
2. **Rust formatter rule, and the `tools/fmt` refusal test** (Sonnet), in
   the same batch as stage 1 so `stitchwort fmt` never meets a file it
   can't print. About 30 min.
3. **Docs** (with stage 1's lane): docs/syntax.md (the "Expressions" row
   for `if`, a section "`if` lines" beside "`let p <- e`"), the guide's
   "Blocks" in chapter 2 (which says "both branches required"), chapter
   7's `decreasing` section (the fact below a check), chapter 8 (steps,
   and "Failing"), chapter 10's "Cases with conditions" for the proof
   form; `docs/codes/E-PARSE.md`. I'd add `Row.at` to the tour's existing
   `19-fail.sw` page, not a new page.
4. **`let p := e else x`** (Opus), if D4064 is yes: parser, lowering to
   the `match`, the redundant-`else` warning, the formatter rule and
   refusal test, docs. About 45 min.
5. **Use it.** Day 9's `settlePockets`, and the hint of D4066 to find
   the rest, including `if c then e else ()` lines that can lose their
   `else ()`.

No stage touches the kernel or `docs/core.md`.

## 10. Questions for Matt

**D4061: add the `if` line: `if c then e` with no `else`, as a line of a
block, means "if `c`, do `e`, then carry on" (`e` a `()`), except that
when `e` can't return, decided by its fitting the empty type `Empty`,
the lines below also know `¬c` and the term is today's nested `if`?**
[rec: yes]

**D4062: in a proof, where there is nothing to "carry on" from, should an
`if` line always be the case split, so `if h: n = 0 then Inl h` closes
that case with any proof and the lines below get `h: n ≠ 0` (§5.5)?** The
alternative allows only branches that prove a contradiction. [rec: yes,
always the split]

**D4063: an exit that gives a value (`if open.isEmpty then known`) keeps
its `else` under this design. Accept that, or add a marked flat form
now?** The candidates are an `else` at the end of the `if`'s line taking
the rest of the block, and a `return` marker (§5.7). [rec: keep `else`
for now; look again once checks are flat]

**D4064: also add `let p := e else x` (the rest of the block when `e`
matches `p`, otherwise the block's value is `x`), as its own step
(§6)?** [rec: yes]

**D4065: the self-hosted formatter refuses files that use the new forms
(they are outside its proved slices) until a later, separately scheduled
lane moves them into a slice with its proofs, as with `let p <-`. Accept
that state for now?** The alternative is to hold the feature until the
slice and its proofs are extended. [rec: yes, refuse for now; file the
slice extension as a ticket]

**D4066: add a hint that offers the `if` line in two places, and sweep
the repo with it: where a `then` branch can't return and its `else` is a
block of several lines (make it a check), and where a line is `if c then
e else ()` (drop the `else ()`)?** [rec: yes]

## 11. Findings, not decisions

- **`Fail.require`.** A std function `Fail.require (ok: Bool) (msg: Text):
  {Fail} ProofBox (ok = True)` (or on a decided proposition) works today
  (§2.3) and gives a named proof without an `if`. Small std ticket.
- **Unnamed `if` facts aren't shown in goals** (§2.1, §7.7): a `?` in an
  `else` doesn't list the hidden `¬P`, and `E-DECREASING` doesn't say
  which conditions are known. SW-4376 did this for guards; the same for
  `if` is a small Sonnet ticket and matters more once the `else` is
  invisible.
- **A plain `Bool` condition gives its branches no fact outside a
  `decreasing` definition** (§2.1). A check inherits this, so `if
  xs.isEmpty then Fail.fail "…"` leaves nothing below unless named.
  Whether an unnamed `Bool` test should always bind its fact is a
  question about `if` itself (cost: the `%plain` form and hashes of
  definitions whose branches would start using it, `branches_use_proof`,
  check.rs:9763); not raised here.
- **An `else` at the end of a line takes exactly one following line at
  the block's column** (§5.7, `O.sw`). Whether that layout is intended or
  an accident of "a line continuing the one before" is worth a look
  whatever D4063 says.

## 12. What this note did not do

No tests, audits or project-wide checks were run (paper lane). The probes
were single-file checks of about twenty small programs. The `tools/fmt`
refusal is read from its parser, not run. That a check has the nested
form's hash follows from its being elaborated by the same calls; it can't
be measured until stage 1 exists. The soundness of "fits `Empty`" rests
on `Empty` having no values and on the kernel's totality; I checked the
std declarations and that operations can't be polymorphic, not the
effect encoding's handling of `Empty` in the kernel. How the equation
generator learns the reading (§7.2) is left to the build. Lean's
behaviour for a named hypothesis after an early `return` was not found in
its reference and is left unchecked.
