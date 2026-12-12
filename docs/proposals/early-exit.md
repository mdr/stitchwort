# Early exit: an `if` with no `else` as a line of a block

**Status:** design note, 12 December 2026 (SW-6679). Nothing is built.
Questions for Matt are D4061 to D4065 (§10).

Claims are marked **[source]** (read at `8ec3b47f3`), **[measured]** (the
release binary built from that commit, on probe files in the lane's
scratchpad; the programs are quoted) or **[docs]** (other languages, from
the page cited). Anything else is my reasoning.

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

**The change.** A line of a block may be an `if` with no `else`. It means:
if the condition holds, the block's value is the branch; otherwise carry
on with the lines below. It is another way of writing the nested form:
`if c then e` followed by the lines `rest` is `if c then e else rest`,
the same term with the same hash, so the lines below know what an `else`
branch knows today.

```
def Board.settlePockets (board: Board) (total: Nat) (known: Map Position Shape) (rounds: Nat):
    {Fail} Map Position Shape
    decreasing rounds
:=
  if rounds == 0 then Fail.fail "the pockets didn't settle"
  let open := board.unobstructedPositions.filter (∉ known)
  if open.isEmpty then known
  let openSet := open.toSet
  …
  if agreed.isEmpty then Fail.fail "no pocket could be settled"
  board.settlePockets total (known.union agreed.toMap) (rounds - 1)
```

**What it should do.** The body is flat, one level deep. `rounds - 1 <
rounds` is found by `auto` from the first line's condition, exactly as it
is in the nested form today (measured, §2.1). No definition's hash
changes, no proof changes, and nothing that parses today changes meaning:
an `if` without `else` is `E-PARSE` today (measured, §2.2).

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
that rule as it is; the flat form inherits it.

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
  through `check_if`. This note applies the same rule one level up: a
  line `if c then e` knows `c` in `e`, the lines below know `¬c`, by the
  rule of an `if`. I agree with that note throughout and reuse its fact
  forms; nothing here changes guards.
- **guard-refinement.md** (D3701) made a guard in a *proof's* `match`
  refine the goal. It doesn't touch `if`: `check_proof_if` still gives
  facts and refines nothing. The flat form in a proof (§5.4) is therefore
  today's `if h: … then … else …`, a split that adds a hypothesis, Lean's
  `by_cases`. Whether a proof's `if` should refine as a guard now does is
  a separate question, as open for the nested form as for the flat one; I
  don't raise it here.
- **decision-match-refines-bool-if.md** is about which term an `if` on a
  proposition compiles to and whether a later `match` finds it. Since the
  flat form produces the nested form's `Expr::If` before elaboration,
  everything that note settled (the term, `unused_proof_if`, the branch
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

Two things stand out. Every one of these that leaves early makes the
leaving explicit (`return`, a diverging `else`); and in the two that have
an `if` without `else` as a plain statement (Lean's `do`, F#), it means
"do this only when the condition holds, then carry on", the opposite of
an early exit. Stitchwort has no `return` and no jumps, so "the block's
value is this" is the only thing an exit can be; but the second point is
the main risk of the recommended design (§7.1).

### 4.2 The table

| | A. `if c then e` on a block line | B. `guard c else e` | C. `if c then return e` | D. `let p := e else x` | E. library, `let Proved h := Fail.require c msg` |
|---|---|---|---|---|---|
| Example | `if open.isEmpty then known` | `guard !open.isEmpty else known` | `if open.isEmpty then return known` | `let Succ rest := rounds else Fail.fail "…"` | §2.3 |
| Exits with a value | yes | yes | yes | yes | no, failing only |
| Fact below | what `else` knows today (§2.1) | the condition as written | as A | the pattern's names; in a proof the `match` refines | the proof, by name |
| Term | the nested `if`'s, same hash | the nested `if`'s with branches swapped: a different term from `if c` on the negation | as A | the two-arm `match`'s | a call and a `match` |
| New keyword | none | `guard`: appears as a word in 125 `.sw` files today (names and comments), and `let guard <- …` is docs/syntax.md's own example | none new, but `return` already names a handler's `| return x => …` clause | none | none |
| Effects | any; nothing special | any | any | `e` runs once, first | `Fail` only |
| Reading risk | the unit-block trap, §7.1 | none | none, but promises a function return it can't keep (§4.3) | none | none |
| Parses today | no (`E-PARSE`) | no | no | no (`E-PARSE`) | yes |

### 4.3 Why not B, C or E as the main form

**B, `guard`.** It reads well for failing checks, since the fact below is
the condition as written. But it turns `if open.isEmpty then known` inside
out (`guard !open.isEmpty else known`), it takes a common name as a
keyword, and its term isn't the `if` the user would otherwise write, so a
proof would see `if !c` or swapped branches. A has the same facts up to a
negation that `auto` and `arithmetic` already handle (§2.1).

**C, `return`.** The marker would remove the reading risk. But `return`
says "the function's result", and sugar for nesting can only end the
block: in a `match` arm, a lambda's body or a `let`'s value block it ends
that block, not the function. Lean pays for a true `return` with an
`ExceptT` translation of the whole `do` block; here that would change
every term it touched, against the requirement that the flat form be the
nested form. A `return` that only works directly under a block-line `if`
is a keyword with nothing to do, and the word already names a handler's
`| return x => …` clause, where it means something else.

**E, the library.** Kept as a std addition (§11), not as the answer: it
can't return a value, and its term isn't the `if`.

**D, `let … else`** is not a rival to A: it is the same idea for patterns,
and §6 proposes it as a second step.

## 5. The recommended design: A

### 5.1 Syntax

```
line  ::= … | exit
exit  ::= "if" (lower ":")? expr "then" expr        -- no `else`; not the block's last line
```

An `if` that is itself a line of a block (a definition's body, a `match`
arm, a lambda's body, a `let`'s value block, a branch written as a block, a
`handle` clause), has lines after it, and has no `else` before the next
line at the block's column, is an **exit line**. The parser's rule is
local: after the `then` branch, an `else` (on the line, or starting a
later line indented at least as far as the `if`'s line, as today)
continues the `if`; a line at the block's column that doesn't start with
`else` makes it an exit line. Everywhere else an `if` needs its `else`, as
now: as the block's last line, as a `let`'s value on one line, as an
argument, inside brackets, after another `if`'s `then` or `else`. Those
stay `E-PARSE`, with a note saying where the form without `else` is
allowed.

The branch may be a block, indented under the `if`:

```
if agreed.isEmpty then
  IO.print "stuck"
  Fail.fail "no pocket could be settled"
board.settlePockets total (known.union agreed.toMap) (rounds - 1)
```

On one line, `;` belongs to the branch, as today (**[measured]**: `if n ==
0 then IO.print "a"; 1 else 2` parses with `IO.print "a"; 1` as the
branch, `J.sw`), so exit lines are lines; `if c then e; rest` is not one.

### 5.2 Meaning

`if c then e` followed by the lines `rest` is `if c then e else rest`;
`if h: c then e` likewise. The lowering (`Lower::block`,
crates/syntax/src/lower/binding.rs:426, which already folds a block's
lines into nested `Let`s and `Seq`s) builds the same `Expr::If` the nested
form builds, with one extra field saying it was written flat, read only by
diagnostics and lints. So:

- **The term and its hash** are the nested form's. No kernel change, no
  cache format change, no std pin moves. `settlePockets` rewritten with
  exit lines in place of its two `if … else`s has the hash it has now.
- **Generated equations** (`f.eq.ifTrue`, `f.eqK`), `f.induct`, `@[time]`
  bounds, `@[tailrec]` (the rest is the `else` branch, so a last-line
  self-call is a tail call) and `byWalking` see the nested `if`.
- **Several exit lines** nest in order: each one's rest is everything
  below it, so the last line of the block knows every condition above it
  failed.

A chain of exit lines is the same term as an `else if` chain:

```
if score ≥ 90 then "A"            if score ≥ 90 then "A"
if score ≥ 75 then "B"            else if score ≥ 75 then "B"
"C"                               else "C"
```

Both stay legal. The style rule for the guide: a table of cases is an
`else if` chain; checks before the real work are exit lines.

### 5.3 Facts in scope

Exactly §2.1's table, with "`else` knows" read as "the lines below know":

- `if rounds == 0 then Fail.fail "…"` in a `decreasing` definition: the
  lines below have `_: ¬((rounds == 0) = True)`, from which `auto` proves
  `rounds - 1 < rounds` (**[measured]** on the nested form, §2.1).
- `if i >= xs.length then …`: below, `_: ¬(i >= xs.length)`; `xs.getLt i`
  checks (**[measured]** nested, `G.sw`).
- `if h: xs.isEmpty then …`: below, `h: ¬xs.isEmpty`, by name.
- A plain `Bool` test outside `decreasing`, unnamed: nothing, as today.

The name in `if h: c then e` is in scope in `e` as `h: c` and in the lines
below as `h: ¬c`. That is the one place where a name's type changes
between the line that binds it and the next; it is the same thing the two
branches of today's `if h:` see.

### 5.4 Effects, handlers, proofs

- **Abilities.** Nothing new: the branch and the rest are the two
  branches of an `if`, which may perform what the block may. The condition
  runs first, once. A condition that performs operations must be a `Bool`,
  as today.
- **`Fail`, `Abort`.** `if c then Fail.fail "…"` type-checks against any
  block, since `Fail.fail` gives any type. This is the common case, and in
  it the two possible readings of the line (§7.1) agree on what runs.
- **Handlers.** An exit line in a `handle` body's block ends that block
  with a value, which goes to the handler's `return` clause like any other
  value of the body. It is not an operation and no handler sees it.
- **`let p <- e` blocks.** An exit line in a block that gives an `Option`
  has an `Option` branch: `if n == 0 then None`. The rest, with its
  `<-` lines, is the `else`.
- **Proofs.** In a theorem the same line is a case split that closes one
  case and carries on with the other's hypothesis:

  ```
  theorem t ∀ (n: Nat): n = 0 ∨ n > 0 :=
    if h: n = 0 then Inl h
    Inr arithmetic
  ```

  The nested form of this checks today (**[measured]**, `H.sw`), through
  `check_proof_if` (`Decidable.elimProof`, constant motive). It adds the
  hypothesis and doesn't refine the goal (§3).
- **Termination.** `decreasing` reads the facts as §5.3 says. Structural
  recursion is unaffected, but note that the flat `settlePockets` trades
  the `match rounds with | Succ rest` for `rounds - 1` and so needs
  `decreasing rounds`; with §6's `let Succ rest := rounds else …` it
  doesn't.

### 5.5 Error messages

- **The last line of a block, or an `if` that isn't a line:** `E-PARSE`
  "expected `else`", as today, with a new note: "an `if` without `else`
  is allowed as a line of a block with lines after it: when the condition
  holds, the block's value is the branch".
- **The branch has the wrong type:** the usual `E-TYPE-MISMATCH` at the
  branch. When the branch is a `()` and the block gives something else
  (`if verbose then IO.print "…"` in a function that returns a `Nat`), a
  note: "an `if` without `else` ends the block with this value when the
  condition holds; to run it and carry on, add `else ()`". This catches
  the other reading wherever the types differ.
- **The rest has the wrong type or an error:** reported where it is, as
  today; messages that name "the `else` branch" of a flat `if` say "the
  lines after this `if`" instead (the extra field of §5.2 is for this).
- **`L-IF-NAME-UNUSED`** fires on `if h: c then e` whose `h` neither the
  branch nor the lines below use, as on the nested form.
- **Goals.** Because the lines below have no visible `else`, a `?` there
  should list the unnamed fact, as SW-4376 did for guards; today it
  doesn't for any `else` (§2.1). Filed as a finding (§11), not a
  condition of this design.

### 5.6 Before and after

Before, today's `settlePockets` (§1). After, the flat one (§1), or with
§6 as well, keeping the structural recursion and today's `match` term:

```
def Board.settlePockets (board: Board) (total: Nat) (known: Map Position Shape) (rounds: Nat):
    {Fail} Map Position Shape :=
  let Succ rest := rounds else Fail.fail "the pockets didn't settle"
  let open := board.unobstructedPositions.filter (∉ known)
  if open.isEmpty then known
  let openSet := open.toSet
  …
  if agreed.isEmpty then Fail.fail "no pocket could be settled"
  board.settlePockets total (known.union agreed.toMap) rest
```

A bounds check that leaves a proof for the lines below:

```
def Row.at (row: Row) (column: Nat): {Fail} Tile :=
  if column >= row.tiles.length then Fail.fail "column ${column} is off the row"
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
written with the pattern's arm first. `x` needn't fail; like an exit
line's branch it is the block's value. The rest gets the pattern's names,
and in a proof the `match` refines the goal as any `match` does. `e` runs
once, before either. Without `else`, a pattern that doesn't cover its
type stays `E-LET-REFUTABLE`, whose note gains "or add `else`". A `let …
else` whose pattern does cover the type warns that the `else` can't
happen. As in Rust, the value before `else` may not be an unbracketed
`if` (its own `else` would be misread). `let p <- e else x` is not
proposed.

It is separate from A in the parser, the lowering and the formatters, and
can be decided and built on its own (D4063).

## 7. Risks

### 7.1 The unit-block trap

In a block whose value is `()`, a reader from Lean, F#, Python, Rust or
Kotlin will read this as "print the details when verbose, then the
summary":

```
def report (verbose: Bool): {IO} () :=
  if verbose then IO.print "details"
  IO.print "summary"
```

Under A it means: when verbose, print the details and stop. Both readings
type-check, since both branches are `()`. This is the only case where
they do: in a block that gives anything else the branch's `()` is a type
error (§5.5), and a branch that never returns (`Fail.fail`, `Abort.abort`)
behaves the same under both.

So the trap is exactly: a block of type `()`, an exit line whose branch
performs an ability and returns. The proposal is a lint at level warning,
`exit-unit` (`L-EXIT-UNIT`): "when `verbose` holds the block ends here,
and the lines below don't run. To run them too, add `else ()`. If ending
here is meant, write the rest under an `else`, or `@[allow "exit-unit"]`."
It doesn't fire when the branch is `()` itself (`if done then ()`, a plain
early finish) or is a call whose declared result is a type variable or an
empty type (it can't return). D4062 asks whether a warning is the right
strength.

If Stitchwort later wants a real conditional statement, the natural
spelling `if c then stmt` will be taken. `if c then stmt else ()` works
today and a `when`-style std function could be added; I think that is an
acceptable price, but it is the irreversible part of this decision.

### 7.2 A forgotten `else` no longer fails to parse

Today a missing `else` is caught by the parser. With A, on any line but
the last it becomes an exit line. The type checker catches it unless the
branch and the rest have the same type, in which case the program means
what the exit line says, which may be what was meant to be written under
an `else` anyway. Low, and the same in every language with `if … return`.

### 7.3 "Block", not "function"

An exit line ends its block. In a lambda (`xs.map (x => …)` with an exit
line) it gives that element's value; in a `match` arm, that arm's; in a
`let`'s value block, the `let`'s value. That is consistent with `let p <-
e` ("what a `None` skips is always the rest of *that* block") and should
be said in the same words in the guide.

### 7.4 Two spellings

An `else if` chain and a run of exit lines are one term (§5.2). The
formatter keeps whichever was written. A hint could offer one for the
other (D4065); without it, style drifts by author.

### 7.5 Unseen facts

The lines below an exit line rely on a fact that no `else` marks and that
a goal doesn't list (§2.1). When `auto` fails there, `E-DECREASING` and
`E-AUTO-NONE` should say which conditions above are known to have failed.
Part of the finding in §11.

## 8. The formatters

**Rust formatter (crates/fmt).** **[source]** It prints the parser's tree;
`if_` (printer/rules.rs:2235) requires `then` and `else` children and
reports anything else as unexpected. A needs a rule for the exit line:
`if c then e` on one line when it fits, else the branch indented two
under the `if`, never an `else`; the lines after it are the block's lines
as for any statement. It must never join an exit line and the next line
into an `if … else`, nor split an `else` off: the AST equivalence check
(crates/syntax/src/equivalence.rs) compares the flat-or-nested field of
§5.2, so a formatter bug that changed the form is caught even though the
term wouldn't change. Giving the exit line its own node kind in the tree
(rather than an `If` node with a child missing) keeps every reader of `If`
nodes that assumes an `else` correct. **[measured]** Today `stitchwort fmt`
refuses a file with one, since it doesn't parse.

**Self-hosted formatter (tools/fmt).** **[source]** Its parser reads an
`if` by expecting `then` and then `else`
(`tools/fmt/src/Syntax/FollowsFormsBinders.sw:504-506`), so a file with an
exit line fails to read and is refused: the required behaviour for a
construct outside the proved slices (D3688, D3704), with no change to
`tools/fmt` and no theorem touched. I read this from the source; the lane
confirms it with a refusal test, as `let p <-` and guarded list items have.
Until the construct is moved into a slice, `tools/fmt` refuses any file
that uses it, which is the state of `let p <-` (D3688) and of guarded list
items (D3959).
Moving it in means a new line form in the slice's grammar, the printing
rule above mirrored, and the proofs extended (same program, idempotence);
that is scope, and Matt's (D4064).

The same holds for `let … else` (§6): a rule in the Rust formatter,
refusal in `tools/fmt`.

## 9. Stages

1. **Parser, lowering, elaborator diagnostics** (Opus: syntax is core,
   D2506). The exit-line node; `Lower::block` folds it into `Expr::If`
   with the flat field; equivalence compares the field; the notes of
   §5.5. Tests: the flat `countdown` of §2.2 (accept), a hash test that a
   flat and a nested definition are the same term, the facts of §5.3 one
   example each, the proof of §5.4, the `E-PARSE` cases of §5.1 and the
   `()`-branch note (reject). About 45 min.
2. **Rust formatter rule, and `tools/fmt` refusal test** (Sonnet), in the
   same batch as stage 1 so `stitchwort fmt` never meets a file it can't
   print. About 30 min.
3. **The `exit-unit` lint** (Sonnet), per D4062, swept across aoc, std,
   rogue and tools/fmt (it can only fire on new code). About 20 min.
4. **Docs** (with stage 1's lane): docs/syntax.md (the "Expressions" table
   row for `if`, a short "Exit lines" section beside "`let p <- e`", the
   lint table), the guide's "Blocks" in chapter 2 (which says "both
   branches required"), chapter 7's `decreasing` section (the fact below
   an exit line), chapter 8's "Failing", chapter 10's "Cases with
   conditions" for the proof form; `docs/codes/E-PARSE.md`. A tour page
   only if Matt wants one: I'd add the flat `Row.at` to the existing
   `19-fail.sw` page instead of a new one.
5. **`let p := e else x`** (Opus), if D4063 is yes: parser, lowering to
   the `match`, the redundant-`else` warning, the formatter rule and
   refusal test, docs. About 45 min.
6. **Use it.** Day 9's `settlePockets`, and a hint (D4065) to find the
   rest.

No stage touches the kernel or `docs/core.md`.

## 10. Questions for Matt

**D4061: add the exit line, `if c then e` with no `else` as a line of a
block, meaning "if `c`, the block's value is `e`; otherwise carry on", as
pure sugar for the nested `if` (same term, same hashes, the lines below
know what `else` knows)?** The alternatives are a `guard c else e`
keyword form, a `return` marker, or a library function only (§4.3).
[rec: yes, this form]

**D4062: in a block that gives `()`, how should `if verbose then IO.print
"…"` followed by more lines be treated, given that it will stop there when
`verbose` holds, where most languages would carry on (§7.1)?** (a) accept
it silently; (b) a warning lint saying what it means and offering `else
()`; (c) an error. [rec: (b)]

**D4063: also add `let p := e else x` (the rest of the block when `e`
matches `p`, otherwise the block's value is `x`), as its own step after
the exit line (§6)?** [rec: yes]

**D4064: the self-hosted formatter refuses files that use the new forms
(they are outside its proved slices) until a later, separately scheduled
lane moves them into a slice with its proofs, as with `let p <-`. Accept
that state for now?** The alternative is to hold the feature until the
slice and its proofs are extended. [rec: yes, refuse for now; file the
slice extension as a ticket]

**D4065: add a hint that offers the exit line where an `if`'s `then`
branch only fails (`Fail.fail`, `Abort.abort`) and its `else` is a block
of several lines, and sweep the repo with it?** Exits that give a value
(`if open.isEmpty then known`) would be left to the author. [rec: yes]

## 11. Findings, not decisions

- **`Fail.require`.** A std function `Fail.require (ok: Bool) (msg: Text):
  {Fail} ProofBox (ok = True)` (or on a decided proposition) works today
  (§2.3) and gives a named proof without an `if`. Small std ticket; its
  doc should point at the exit line once that exists.
- **Unnamed `if` facts aren't shown in goals** (§2.1, §7.5): a `?` in an
  `else` doesn't list the hidden `¬P`, and `E-DECREASING` doesn't say
  which conditions are known. SW-4376 did this for guards; the same for
  `if` is a small Sonnet ticket and matters more once the `else` is
  invisible.
- **A plain `Bool` condition gives its branches no fact outside a
  `decreasing` definition** (§2.1). The flat form inherits this, so
  `if xs.isEmpty then …` leaves nothing below unless named. Whether an
  unnamed `Bool` test should always bind its fact is a question about
  `if` itself (cost: the `%plain` form and hashes of definitions whose
  branches would start using it, `branches_use_proof`, check.rs:9763); not
  raised here.

## 12. What this note did not do

No tests, audits or project-wide checks were run (paper lane). The probes
were single-file checks of ten small programs. The `tools/fmt` refusal is
read from its parser, not run. The claim that `settlePockets` keeps its
hash under exit lines follows from the lowering producing the same
`Expr::If`; it can't be measured until stage 1 exists. Lean's behaviour
for a named hypothesis after an early `return` was not found in its
reference and is left unchecked.
