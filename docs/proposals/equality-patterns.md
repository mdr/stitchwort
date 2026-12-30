# Equality patterns: a repeated name means "these parts are equal" (SW-5883)

**Status:** design note, 4 December 2026. Stages 1 (SW-5887), 2 (SW-5888)
and 3 (SW-5889) are built; D3947 and D3948 answered yes. Builds on [non-linear-patterns.md](non-linear-patterns.md) (SW-5877,
"the research note" below), whose survey and repo counts are not repeated.
D3946 (Matt, 4 Dec): yes, a repeated name means equality, designed first,
then built on guards.

Claims are marked **[probed]** (main's release binary, probe files in this
lane's scratch folder `sw-5883/p/src/Probe/`), **[source]** (file:line in
the repo), or **[inferred]**.

## 1. In short

**The problem.** Day 4 says "two exact colours merge when they are the same
colour" with two names and a test:

```
  | Exactly first, Exactly second => if first == second then Exactly first else Clash
  | _, _ => Clash
```

and the form Matt wants, `| Exactly c, Exactly c => Exactly c`, checks
today but silently means "any two colours, answer the second" (the research
note, section 1).

**The change.** A name written more than once in one arm's patterns binds
at its first occurrence; each later occurrence becomes a fresh, hidden
variable, and the arm gets the condition "equal to the first", placed before
any condition the user wrote. So

```
  | Exactly c, Exactly c => Exactly c
```

is *exactly* the arm

```
  | Exactly c, Exactly c✝ if c = c✝ => Exactly c
```

with the same kernel term and hash as that guard written by hand. Where a
pattern can't fail (`let`, a lambda, a plain `for`), a repeat is an error
instead, `E-PATTERN-REPEAT`.

**What it should do.** Day 4's `merge` reads as the puzzle says it. Proofs
get what a guard gives today, with nothing new in the checker: `c = c✝` in
the arm, `c ≠ c✝` below it, the guard's equation and `match induct` case.
Measured: the guard form and the hand-written `if` are one term; estimated:
four lanes, about 2 hours of agent time in all.

## 2. Lowering

### 2.1 The rule

For each arm (match arms, a definition's arms, the clause lambdas `match |`,
`match some |`, `matches |`, and a `some p in xs` generator), reading the
patterns left to right, depth first, as they are written:

1. The first occurrence of a name binds it, as now.
2. Each later occurrence of the same name is replaced by a fresh variable,
   `%repeat<k>.<name>` (a `%` name, so users can't write or capture it,
   like `%chain`, `crates/syntax/src/ast.rs:75-78` **[source]**).
3. The arm's guard becomes `first = later₁ && first = later₂ && … && c`,
   one equation per later occurrence in the order written, each against
   the *first* occurrence, then the user's condition `c` if there is one.

What counts as a name: a lowercase leaf in a pattern is always a variable,
and an uppercase one a constructor (`Tok::Lower` gives `Pattern::Var`,
`crates/syntax/src/lower/patterns.rs:350-352` **[source]**). So `| Red, Red`
and `| AnyColor, AnyColor` are not repeats, and the rule needs no name
resolution: it is a lowering step in `crates/syntax/src/lower/`, beside the
or-pattern check `unshared_name` (`patterns.rs:255`), and needs no
elaborator change except display (2.6) and messages (2.4). `_` never
repeats. `_first` is a name and does repeat (Erlang's `{_N,_N}` does the
same); `L-UNUSED-PATTERN` doesn't fire on it, since the guard uses it.

Where in the code: every written arm goes through `Lower::arm_parts`
(`crates/syntax/src/lower/matching.rs:69`), called for `match` arms
(`matching.rs:57`), clause lambdas (`binding.rs:826`) and, through the
clause lambda, a definition's arms (`definitions.rs:144-160`). The
comprehension's `some` generator builds its `Alt` itself
(`comprehension.rs:160-163`) and calls the same helper. A definition's
header parameters are prepended to the equation's patterns *after*
`arm_parts` (`definitions.rs:149-150`), so they are outside the arm, as
section 3.3 wants.

### 2.2 Same term as the hand-written guard **[probed]**

`stitchwort dev term --full` of the guarded `merge`, written once with
`first`/`second` and once with `c`/`c2`:

```
value: _ other => case _ of { AnyColor => other | Exactly first => case other of { AnyColor => _ | Exactly second => if first = second then Exactly first else Clash | Clash => Clash } | Clash => … }
value: _ other => case _ of { AnyColor => other | Exactly c => case other of { AnyColor => _ | Exactly c2 => if c = c2 then Exactly c else Clash | Clash => Clash } | Clash => … }
```

They differ only in binder names, which aren't hashed (local variables are
de Bruijn indices, `docs/core.md:599` **[source]**). The lowering produces
the second shape with `c2` spelled `%repeat1.c`, so a repeat arm and the
guard written by hand have the same hash. (The research note's finding 4,
that `dev term` prints no hash, still holds; this is the same argument.)

The joined condition is also the hand-written one: `| (a, b) if a = b &&
flag` and `| (a, b) if a = b ∧ flag = True` both print `if a = b ∧ flag
then …` **[probed]**, and three occurrences, `| (a, b, c) if a = b ∧ a =
c`, print `if a = b ∧ a = c` **[probed]**. So `| (a, a, a)` lowers to the
second form, comparing each later occurrence with the first.

### 2.3 Which equality

`=`, decided by the type's `DecEq` instance, the proposition form, not
`==`'s `Bool`. The research note (section 3) showed why: the decision gives
the arm `c = c✝` and the arms below `c ≠ c✝`; `==` gives no facts. So day 4
switching from `if first == second` changes `merge`'s hash and the shape its
proofs see (section 6).

### 2.4 A type without `DecEq`

The condition is elaborated like any guard, so the instance search and its
failure are a guard's: `E-INSTANCE-NONE` for a function type, and for a type
variable the note "ask for its instance with `[auto decEq: DecEq a]`" (the
research note, section 3, **[probed]** there). The guard is marked in the
tree as coming from a repeat (2.7), so the message talks about the repeat,
not about an `=` the user never wrote:

```
[E-INSTANCE-NONE] Error: `f` is written twice in this arm, which compares the two, but `Nat → Nat` has no `DecEq`
   ╭─[ src/Main.sw:4:18 ]
 4 │   | Pair f g, Pair f h => …
   │        ┬         ┬
   │        │         ╰── compared with the first `f`
   │        ╰── first written here
   │ Note 1: functions can't be compared
   │ Note 2: if these are two different values, give the second its own name
```

For a type variable, Note 1 is the existing one about `[auto decEq: DecEq
a]`. No new code: the cause is the missing instance.

### 2.5 Nested patterns, or-patterns, implicit fields

- **Nested.** Depth doesn't matter: `| Node l x r, Node l x r` is three
  equations, `l = l✝ ∧ x = x✝ ∧ r = r✝`. (`| t, t` is one, on the whole
  tree: the same cost, section 4.2.)
- **Or-patterns.** Each alternative of an or-pattern binds the same names
  already (`E-OR-PATTERN-BINDS`, `patterns.rs:251-293` **[source]**), and
  the arm is checked once per alternative (D3694). A name bound in an
  or-pattern counts as one occurrence; if it also occurs outside the
  or-pattern, the later occurrence (outside it) is renamed and compared
  as usual: `| (Left a | Right a), Some a => …` is "either side, equal to
  what the option holds". A repeat *inside* one alternative (`| (a, a) |
  (a, _)`) is refused for now with `E-PATTERN-REPEAT`: the arm has one
  condition, tested for whichever alternative matched, and the hidden
  variable would exist in only one of them. Call I made; allowing it needs
  a condition per alternative, which guards don't have.
- **Implicit fields**, `[n := k]`, are patterns like any other: a `k`
  written twice compares. Where the types already force the two equal (an
  index fixed by another argument, Agda's dot pattern), the test still
  runs and needs `DecEq` at the index's type; it always succeeds. Asking the
  checker to skip it is left out (section 8).

### 2.6 How it shows in goals and messages

The hidden variable is shown as the user's name with a dagger, `c✝`, which
is what goals already write for a variable a proof can't refer to
(`check.rs:1146-1147`, `goals.rs:139` **[source]**), numbered `c✝¹` for a
third occurrence. That is a small rule in the name display: a
`%repeat<k>.<name>` binder shows as `<name>✝`. Without it the goal would
print the `%` name (`goals.rs:2467` lists `%x` among names shown as is
**[source]**). So in a proof's arm:

```
c: Color
c✝: Color
c = c✝
⊢ …
```

The same holds for the guard's equation (`f.eq3 (c c✝: Color) (guard: c =
c✝) …`) and for `match induct`, whose case takes one binder per occurrence
and then the equality, named by position as now (section 4.5).

**Calls I made.** No substitution: after the test, the arm keeps both
variables and the fact, as the hand-written guard does, rather than
rewriting `c✝` to `c` (which Agda and Lean do for forced patterns). It keeps
"same term as the guard", D3946's "build it on guards"; substitution would
be a different term and a later, separate change.

### 2.7 The tree

`ast::Alt` (and `Decl::Equation`, which carries an arm's guard,
`definitions.rs:151-158`) keeps the guard as an ordinary `Guard`, plus a
list of the repeats it came from, `(first: Name, later: Name)`, each with
its written span. The elaborator reads it in three places only: the
missing-instance message (2.4), the coverage note (section 4.4) and the
editor (section 4.1). Navigation needs it too: go to definition on a later
occurrence goes to the first, and renaming either renames all, so the later
occurrence's span is a *reference* to the first binder in the index, not a
binder of its own.

### 2.8 With the user's own condition

- **Unnamed** `| (a, a) if a > 0 => …` is `if a = a✝ && a > 0`. The
  equality is decided first, so the user's condition may assume it.
- **Named**, `| (a, a) if h: a > 0 => …`: `h` would have to name only the
  user's part of a conjunction the lowering built. Call I made: an error
  for now (`E-PATTERN-REPEAT`, section 5), with the note to write the
  equation into the named condition by hand (`| (a, b) if h: a = b ∧ a >
  0`). No arm in the repo is of this shape (there are no repeats yet), and
  allowing it later is additive.
- **An absurd arm** (`| p, ()`, no body) can't have a condition
  (`matching.rs:240-250` **[source]**), so a repeat in one is the same
  error with "the comparison would test nothing".

## 3. Scope: where a repeat is allowed

### 3.1 What each place does today **[probed]**

`Probe/Scope.sw` and `Probe/Refut.sw`:

| Written | Today | After |
|---|---|---|
| def arm `\| Exactly c, Exactly c => c` | checks; second hides first; `L-SHADOW` hint | equality |
| def arm `\| (a, a, a) => True` | checks; `W-REDUNDANT` on `\| _`; **no `L-SHADOW`** | equality |
| `match … with \| (x, x)` | checks; `W-REDUNDANT` on `_` (research note) | equality |
| clause lambda `match some \| (a, a) => a` | checks; `W-MATCH-TOTAL`; no `L-SHADOW` | equality |
| `matches \| (a, a)` | checks; `W-MATCH-TOTAL` | equality |
| comprehension `some (Some a, a) in ps` | checks, nothing reported | equality (it lowers to `match some \| p`) |
| or-pattern `\| (Left a \| Right a), Some a` | checks; `L-SHADOW` | equality |
| `let (a, a) := p` | checks, nothing reported | `E-PATTERN-REPEAT` |
| lambda pattern `((a, a)) => a` | checks, nothing reported | `E-PATTERN-REPEAT` |
| comprehension `(a, a) in ps` | checks, nothing reported | `E-PATTERN-REPEAT` |
| lambda parameters `a a => a` | checks; `L-SHADOW` | `E-PATTERN-REPEAT` |
| `def two (x: Nat) (x: Nat)` | `E-DUPLICATE-PARAMETER` | unchanged |
| `match induct … \| eq1 a a rest …` | checks, nothing reported | unchanged (finding 3) |
| header `(x: Nat)` and arm `\| [x, ..rest]` | checks; `L-SHADOW` | unchanged: hiding (3.3) |

A refutable pattern in those irrefutable places is already an error
(`E-LET-REFUTABLE` for `let` and a lambda's pattern, `E-FOR-REFUTABLE` for a
generator **[probed]**), so a repeat there, which can fail, is refused for
the same reason. Its own code, rather than those two, because their messages
are about a constructor the pattern misses ("it doesn't match `None`"), and
the fix differs: "match with `match`, where the repeat compares", or "give
each its own name".

### 3.2 Parser and formatters

Nothing changes in the lexer, the parser, the Rust formatter or `tools/fmt`:
every row above already lexes, parses and checks **[probed]**, and
`stitchwort fmt` leaves the probe file with `| Exactly first, Exactly first`
unchanged **[probed]**. The change is in lowering, below the lossless tree
both formatters read. No construct moves into or out of a `tools/fmt`
slice's grammar, so D3688 is not touched. The formatter proofs are about
text, not what a pattern means, so they are unaffected **[inferred]**; but
if `tools/fmt`'s own sources repeat a name in an arm today, their meaning
changes, which stage 1 finds (section 7).

### 3.3 Names from outside the arm

A name bound outside the arm (a header parameter, an enclosing lambda or
`let`, an outer `match`'s variable) is **not** compared. The arm's binding
hides it, as today, with `L-SHADOW`. Elixir draws the same line: a repeat
inside one pattern compares, a variable from outside is rebound unless
pinned (`^x`). Stitchwort gets Elixir's split without a pin, because
comparing with an outer value is already a guard, `| y if y = x =>`.

Why not compare with outer names too (Erlang's rule): it would silently
change the meaning of existing, idiomatic code such as `match k with |
Succ k => …`, which `L-SHADOW` deliberately allows (`lint_shadow.rs:7-8`
**[source]**), and of every arm that reuses a header parameter's name.
The cost is that `def remove (x: a): List a → List a | [x, ..rest] => rest`
still hides `x`, which a reader used to the feature may misread. That
choice is D3947.

## 4. Hazards and mitigations

### 4.1 A typo becomes a test

Copying an arm and forgetting to rename gives `| Pair a b, Pair a b` where
`Pair a b, Pair c d` was meant: it checks, and quietly matches less. The
backstops:

- Where no catch-all follows, the arm covers nothing, so `E-NONEXHAUSTIVE`
  fires (4.4).
- Where one follows (`merge`'s `| _, _`), nothing does. A lint can't tell
  a wanted repeat from a typo, so a warning on every repeat would fire on
  every use; I don't recommend one.
- **The editor shows it.** Hover on a later occurrence says "compared with
  `a` (column 9): this arm matches only when they are equal", and the later
  occurrence gets the semantic token of a reference, not a binder, so it is
  coloured as a use. Cheap, always visible where code is read, and fires on
  nothing. Stage 3.
- Goals show the comparison (`a = a✝`) wherever a proof meets the arm.

Rust's E0416 text exists for the same reason; there, the cost is a
rejected program, here an arm that matches less.

### 4.2 Hidden cost

`| tree, tree => …` runs the type's `DecEq` on two whole trees, with no
`==` on the page. The cost is the guard's (the same term), linear in size
for derived instances. Mitigation: the guide says it in the paragraph that
introduces the feature; the hover above names the comparison. A whole-value
repeat on a big structure is the case to avoid, and is the natural form only
where the user wanted that comparison anyway.

### 4.3 Shadowing of an outer name

Section 3.3. The one change: today `L-SHADOW` misses a repeat inside a
single pattern (`(a, a, a)` gets no hint, **[probed]**); after the change
there is nothing left there to miss, since those become comparisons.

### 4.4 Coverage

A repeat arm covers nothing, like a guarded arm (D2371): `| x, x => …`
alone is `E-NONEXHAUSTIVE`, and no later arm is `W-REDUNDANT` because of
it. That falls out of lowering to a guard. Two messages need wording, as
the user wrote no `if`:

- `E-NONEXHAUSTIVE`'s label on the arm: "this arm repeats `x`, which
  compares, so it covers nothing" (today's guard label is "this arm has a
  condition, so it covers nothing", guide `03-data.md:419-428`).
- `W-MATCH-TOTAL` no longer fires on `match some | (a, a)`, correctly.

### 4.5 Proofs about such a function **[probed]**

`Probe/Proofs.sw` checks, on the guarded `merge` that the repeat will lower
to:

```
theorem mergeSameColor ∀ (c: Color): (Exactly c).merge (Exactly c) = Exactly c :=
  Requirement.merge.eq3 c c byComputing

theorem mergeDifferent ∀ (a b: Color) (h: a ≠ b): (Exactly a).merge (Exactly b) = Clash :=
  match same: a = b with
    | True => (h same.read).impossible
    | False => byComputing

theorem mergeIdempotent ∀ (x: Requirement): x.merge x = x :=
  match x with
    | Exactly c => mergeSameColor c
    | _ => byComputing
```

Two things a user meets: `(Exactly c).merge (Exactly c) = Exactly c` is
**not** `byComputing`, since `c = c` is stuck on `c` ("computing the left
side gives `if c = c then Exactly c else Clash`"); the equation with the
guard's proof is the way. And `merge` isn't recursive, so it has no
`merge.induct` (`E-NO-INDUCT`).

For `match induct`, `Probe/Induct.sw` uses a recursive guarded function,
which `| [a, a, ..rest] => 1 + repeats [a, ..rest]` would lower to:

```
def repeats: List Nat → Nat
  | [a, b, ..rest] if a = b => 1 + repeats [b, ..rest]
  | [_, ..rest] => repeats rest
  | [] => 0
```

Its case `| eq1 a b rest same below` has `same: a = b` and the induction
hypothesis `below: repeats [b, ..rest] ≤ Succ rest.length`, and the next
case `notArm1: ∀ (b: Nat) (rest1: List Nat) => rest = [b, ..rest1] → x ≠
b`, the mismatch **[probed]**. With the repeat, `b` is shown as `a✝`.

## 5. Messages and docs

**New code `E-PATTERN-REPEAT`** ("a name is written twice where a pattern
can't fail"), for `let p := e`, `let p <- e`, a lambda's patterns and
parameters, a `for p in xs` generator without `some`, a named guard with a
repeat (2.8), an absurd arm with one, and a repeat inside one alternative of an or-pattern (2.5):

```
[E-PATTERN-REPEAT] Error: `a` is written twice in this pattern, but a `let` can't fail
   ╭─[ src/Main.sw:5:11 ]
 5 │   let (a, a) := p
   │        ┬  ┬
   │        │  ╰── written again here
   │        ╰── first written here
   │ Note: in a `match` arm, writing a name twice matches only when the parts are equal; here, give each its own name, or use `match` to say what happens when they differ
```

with "a lambda's parameters can't fail", "a `for` without `some` keeps
every element" (note: "write `some` before the pattern to keep only the
elements whose parts are equal") and so on. Its `docs/codes/` page and
`explain` entry, with broken and fixed examples.

**Changed wording:** `E-INSTANCE-NONE` from a repeat (2.4) and the
`E-NONEXHAUSTIVE` label (4.4). No other new code.

**`docs/syntax.md`:** the patterns paragraph (around line 255) gets one
sentence, "A name written twice in an arm's patterns matches only when the
parts are equal: see Guards"; "Guards: `| p if c => e`" (line 3282) gets a
subsection, "A repeated name", with the rule of 2.1, the same-term
statement, three or more occurrences, or-patterns, outer names (3.3), the
`c✝` display, and the table of where it is an error.

**Guide:** `docs/guide/03-data.md`, "Conditions on cases", a paragraph
and a checked snippet after the guard example: `merge` written with the
repeat, a `test`, and a sentence that it is the guard `if c = c2` written
for you. An `errors/` snippet for `E-PATTERN-REPEAT`.

**Feature tour:** a newcomer would enjoy this one (Matt asked for it), so
`web/guide/` gets a page (the next number after
`30-decreasing.sw`): `merge` and `| [a, a, ..rest]` counting repeats.

## 6. Day 4

The AoC session's work, after stage 2: `Requirement.merge`'s third arm
becomes `| Exactly c, Exactly c => Exactly c`. The function's hash changes
(the test goes from `==` to `=`), and nothing in the day proves anything
about `merge` today (`grep merge` finds only its uses in
`Day04.sw:40-47` **[source]**), so no proof moves. The other six arms the
research note found (`List.removeFirst` and friends) compare against a
header parameter, which stays hiding (3.3), or do work in the `else`; none
is shorter with a repeat, so none changes.

## 7. Stages

Estimates are agent time, set at about a third of a first guess.

| Stage | What | Model | Estimate | Targeted tests |
|---|---|---|---|---|
| 1 | Detection of repeats in lowering (one helper over an arm's patterns, 2.1). `E-PATTERN-REPEAT` in the irrefutable places (section 5), its page and `explain` entry; **and, for now, also in arms**, so that the verifier and Overmind's whole-repo checks list every existing arm that repeats a name and relies on hiding. Those are renamed (each keeps today's meaning) in the same or a follow-up DeepSeek lane | Opus (core language: patterns) | 35 min | new `examples/reject/pattern-repeat-{let,lambda,lambda-params,for,arm}.sw`; the `L-SHADOW` tests in `crates/driver/tests/elaboration/lints.rs` by name |
| 2 | The equality: in arms, the error becomes the rename and guard (2.1, 2.5, 2.8); the repeat list on `Alt`/`Equation` (2.7); `c✝` display (2.6); the instance and coverage wording (2.4, 4.4); navigation of the later occurrence (2.7). `docs/syntax.md`, guide paragraph and snippets, feature-tour page | Opus | 50 min | new `examples/accept/pattern-repeat-{merge,three,nested,or,guard,induct}.sw` (the `induct` one with section 4.5's proofs, the `merge` one with a `theorem` that it equals the hand-written guard version by `byComputing`); `examples/reject/pattern-repeat-no-deceq.sw`; `examples/goals/pattern-repeat.sw` for the `c✝` display; the guide snippets |
| 3 | Editor: hover on a later occurrence names the comparison, and its semantic token is a reference (4.1) | Sonnet | 20 min | the LSP hover and semantic-token tests by name, one new case each |
| 4 | Day 4's `merge` as `\| Exactly c, Exactly c` | AoC session | 5 min | `check` of the day 4 namespace |

Order: 1, then 2 once stage 1's whole-repo findings are fixed (otherwise an
existing arm silently changes meaning); 3 and 4 after 2, in parallel.
Stage 1 is what D3945 proposed, kept as the migration step and as the
permanent error where a pattern can't fail. Stage 2 has no hash change for
existing code: by then no arm repeats a name.

## 8. Not covered

- **Forced repeats** (an index another argument already fixes): tested
  like any other, needing `DecEq` at the index's type. Skipping the test
  there, as Agda and Idris do, needs the checker to prove the equation
  first; left for if it is ever wanted. I did not probe an indexed case.
- **Substituting** `c✝` by `c` in the arm (2.6): a different term; not
  proposed.
- How many arms in the repo repeat a name today: stage 1's error counts
  them, as a lane may not run whole-repo checks.
- A named guard with a repeat (2.8) is refused, not designed.

## 9. Decisions for Matt

**D3947: a repeat compares only within one arm; a name from outside it
(a definition's parameter, an enclosing `let` or `match`) is still hidden,
not compared?** [rec: yes]
- *The problem.* `def remove (x: a): List a → List a | [x, ..rest] => rest`
  looks like "a list starting with `x`". Under the rule here it isn't: the
  arm's `x` hides the parameter, as today (with an `L-SHADOW` hint).
  Erlang would compare.
- *The change.* None beyond the rule: compare within one arm, as Elixir,
  Miranda and Curry do; outer names keep hiding.
- *What it should do.* Existing code keeps its meaning: `match k with |
  Succ k`, a deliberate idiom the lint allows, would otherwise become a
  comparison, as would every arm reusing an outer name. Comparing with an
  outer value stays a guard, `| [y, ..rest] if y = x`. The alternative
  (compare with outer names too) needs a whole-repo migration and makes
  every arm's meaning depend on what is in scope above it.

**D3948: close D3945 as replaced: a repeat is an error only where a pattern
can't fail (`let`, lambdas, a plain `for`), with a new code
`E-PATTERN-REPEAT`, and means equality in arms?** [rec: yes]
- *The problem.* D3945 asked to make every repeat an error; D3946 then gave
  repeats in arms a meaning. In `let (a, a) := p` or `(a, a) => a` the
  equality can't apply (they can't fail), and today they silently hide,
  with no hint at all **[probed]**.
- *The change.* `E-PATTERN-REPEAT` there (section 5). For one batch it
  also covers arms, as stage 1, to find existing code relying on hiding
  before the meaning changes.
- *What it should do.* Every repeat either compares or is refused; none
  hides silently. Lambda parameters `a a => a`, today an `L-SHADOW` hint,
  become an error, matching `def two (x: Nat) (x: Nat)`'s
  `E-DUPLICATE-PARAMETER`.

**Calls I made.** `=` by `DecEq`, the proposition form. Lowering in
`crates/syntax/src/lower/`, by spelling (lowercase is a variable). Each
later occurrence compared with the first, left to right, before the user's
condition. No substitution. Hidden variables shown `c✝`. A named guard,
an absurd arm or one or-pattern alternative with a repeat refused for now. `_x` repeats; `_` doesn't. No
lint for typos; an editor hover instead. Forced repeats still tested. No
new code for the missing instance; one new code, `E-PATTERN-REPEAT`.

## 10. Findings

1. **`L-SHADOW` misses repeats inside one pattern.** `| (a, a, a)`, `let
   (a, a)`, `((a, a)) =>` and `(a, a) in ps` get no hint, while
   `| Exactly c, Exactly c` (two columns) and `a a =>` do **[probed]**.
   Stage 1 makes it moot for patterns; worth knowing if stage 1 is delayed.
2. **`match same: a = b with | True =>` gives a `Bool` test fact**, `same:
   a == b`, which needs `.read` to be the proposition `a = b` **[probed]**
   (the note says so). A reader writing `a = b` may expect the proposition
   straight away; possibly worth a look by whoever owns test facts.
3. **`match induct` accepts a repeated binder name** (`| eq1 a a rest …`)
   with no message **[probed]**; the second hides the first. Like lambda
   parameters, probably `E-DUPLICATE-PARAMETER`'s business. Small ticket.
4. **`(Exactly c).merge (Exactly c) = Exactly c` is not `byComputing`**,
   since `c = c` is stuck on a variable `c` **[probed]**. With repeats this
   will be the first thing a user tries to prove. A `DecEq` lemma
   "deciding `x = x` is `True`" that `byComputing` or `simp`-style
   rewriting uses, or a line in the guide, would help; I didn't look for an
   existing one beyond the equation route.
5. **An equation's absurd-pattern helper parameters are hard to supply by
   hand**: `merge.eq4`'s `notArm1: x1 ≠ AnyColor` can't be given by
   `byComputing` **[probed]**; the `match` on the decision is the practical
   route. Known shape, noted only for the guide's example choice.

## 11. Working friction

- **`dev/briefs/design.md` against the brief.** It forbids `stitchwort`
  runs and wants the note in `docs/proposals/` with a commit; the brief
  overrode all three explicitly, which was enough. No time lost.
- **Proof-writing names.** `Left`/`Right` for `∨` (it is `Inl`/`Inr`) and
  `absurd` (it is `.impossible`) each cost a probe rerun; the compiler's
  notes said what to write, so about a minute in all. The crib in
  `docs/syntax.md` could list `Inl`/`Inr` and `.impossible` beside `Both`.
- Otherwise none: the research note's file:line pointers and its probes
  made this quick.
