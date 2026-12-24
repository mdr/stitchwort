# Patterns in a handler clause's argument (SW-7602)

**Status:** step 1 of [§7](#7-plan-and-estimate) is built (24 December
2026): a clause's argument may be a pattern that can't fail, in `handle` and
`match reify`. The rest waits for D4195: patterns that can fail and several
clauses for one operation (question 2), and repeated names (question 3).
Until question 3 is answered, a name written twice in a clause that takes its
argument apart is refused (`E-PATTERN-REPEAT`), and `| ask n, n => …` checks
as before. In `match reify` the pattern is a `let` too, not a nested pattern
of the `match` as §4 has it, so both forms mean the same. §2 describes the
compiler before step 1.

Claims are marked **[source]** (read in the code at `fee023aa33`),
**[ran]** (a release binary built from a lane branched from that commit;
the probes are in [Appendix A](#appendix-a-the-probes)) or **[estimated]**.

## 0. An earlier decision covers the syntax

The syntax is already decided, written down and parsed. Only the
elaborator refuses it.

- [declaration-syntax.md](declaration-syntax.md) §2.11 (question 5,
  "Handler clause `| op x, k => body`? **Yes.**") says the argument is "an
  atomic pattern" and lists `| op (a, b), k`, `| op { x, .. }, k`,
  `| op ((a, b), c), k`, `| op [a, b], k` and `| op (Just x), k` as clauses
  the parser must read.
- `docs/syntax.md` (line 446) tells the user: "The argument is one atomic
  pattern, so bracket a tuple: `| op (a, b), k => …`."
- The parser reads a pattern there, and its own error for `| op a, b, k`
  says "an operation takes one argument; bracket a tuple: `(a, b)`"
  **[ran]**. Following that advice gives `E-HANDLER`.
- The AST holds a `Pattern` (`Clause::Op`), the shadowing lint already
  walks it as one, the Rust formatter prints it, and the self-hosted
  formatter's tree has `argument: Pattern` **[source]**.

So a pattern that can't fail (a tuple, a record, a one-constructor type,
nested) follows from that decision and needs no new one: it is the
elaborator catching up with the documented syntax. I'd build it as a bug
fix (question 1 only asks Matt to confirm that reading).

What that decision does not cover, and this note asks: patterns that can
fail (`0`, `Some x`, `"ROCKALL"`), and so several clauses for one
operation; repeated names; and whether `return` and several arguments
change too.

## 1. In plain words

**The problem.** An operation takes one argument, so anything with two
inputs takes a tuple, and every handler clause takes it apart on its next
line. From the sample service (`docs/proposals/microservices/layered.sw`):

```
def fakeCourier (prog: () → {Courier | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Courier.quote parcel, resume =>
      let (postcode, weight) := parcel
      resume (if postcode == "ROCKALL" then Err "no service" else Ok weight.grams)
```

`parcel` is a name invented only to be taken apart. Function clauses,
`match` arms, `let` and lambdas all take a pattern in that position.

**The change.** The clause's argument may be any atomic pattern, as the
syntax page already says. If question 2 is yes, one operation may also
have several clauses, tried in order like `match` arms.

**What it should do.**

```
    | Courier.quote (postcode, weight), resume =>
      resume (if postcode == "ROCKALL" then Err "no service" else Ok weight.grams)
```

and, with several clauses (question 2):

```
    | Courier.quote ("ROCKALL", _), resume => resume (Err "no service")
    | Courier.quote (_, weight), resume => resume (Ok weight.grams)
```

In the two sample services that is four clauses, each one line shorter
and one invented name fewer **[source]** (counted in `layered.sw` and
`parcels.sw`). It makes no program faster or slower: the checked term is
the one the hand-written form gives (§4).

## 2. Today

All **[ran]** unless marked.

| Written | Result |
|---|---|
| `\| Ask.ask n, resume =>`, `\| Ask.ask _, resume =>`, `\| Ask.tell (), resume =>` | checks |
| `\| Courier.quote (postcode, weight), resume =>` | `[E-HANDLER] Error: a clause's argument is a name, `_` or `()`` |
| `\| Ask.ask 0, resume =>` | the same `E-HANDLER` |
| `\| Courier.quote postcode, weight, resume =>` | `[E-PARSE] Error: an operation takes one argument; bracket a tuple: `(a, b)`` |
| two clauses for `ask` | `[E-DUPLICATE] Error: two clauses for `ask`` |
| `\| Ask.ask n, n => n 1` | checks; only the hint `L-SHADOW` ("`n` hides the `n` bound by the enclosing handler clause") |
| `\| return (a, b) => a` | `[E-PARSE] Error: expected a name for the result, but found `(`` |
| `ask: Nat → Text → {Ask} Nat` | `[E-ABILITY] Error: an operation's type must be `A -> {Ask …} B`` |
| `let (postcode, weight) := parcel` or `match parcel with …` as the clause's first line | checks |
| `pick: (b: Bool) → {Pick} Reply b`, the clause matching on `b` and resuming with a `Nat` in one arm and a `Text` in the other | checks: the match refines `resume`'s type |
| a `match` on the argument that misses a case | `[E-NONEXHAUSTIVE] Error: missing case: no alternative of this `match` matches `None``, with `try: add `\| None => ?`` |

Where it happens **[source]**:

- **Parser:** `handler_clause` (`crates/syntax/src/parser/declarations.rs`)
  calls `pattern` for the argument, then wants `,` and a name or `_`. A
  `return` clause takes a name or `_` only.
- **Elaborator:** `crates/elab/src/effects.rs`, in the loop over a
  handler's operations: `Pattern::Var`, `Wildcard` and `Absurd` (the `()`)
  are taken; anything else is the `E-HANDLER` above. The clause becomes
  the term `x => k => body`, an argument of the ability's eliminator.
  `match reify` (`crates/elab/src/reify.rs`) has the same three-way test
  and the same message, then builds an ordinary `match` whose patterns are
  `op arg`: there, a pattern argument would go straight into the match
  compiler.
- **Other clause forms:** `match` arms, function clauses, clause lambdas,
  `let` and lambda parameters all take patterns; `let` and lambdas need
  one that can't fail (`E-LET-REFUTABLE`), arms are tried in order and
  checked for missing cases (`E-NONEXHAUSTIVE`) and arms that can't be
  reached.
- **Formatters:** the Rust formatter treats a handler clause as an arm
  and already prints pattern arguments (`| Courier.quote { x, .. }, resume
  => resume 1`, **[ran]**). The self-hosted formatter (`tools/fmt`) parses
  the argument with its pattern parser into `OperationClause … (argument:
  Pattern)` (`Syntax/Statements.sw`, `Syntax/Expr.sw`). `handle` is in its
  tree but outside its proved slices (slice 1 is names, brackets, tuples,
  lists, applications and operators; slice 2 adds binders), so it refuses
  such a file as outside the slice, before and after this change.

## 3. The change, by example

| Written | Meaning |
|---|---|
| `\| Courier.quote (postcode, weight), resume => e` | tuple |
| `\| Log.info { message, fields }, resume => e` | record (with `..` for the rest, as elsewhere) |
| `\| Door.open (MkKey code), resume => e` | a constructor, bracketed as a lambda's is |
| `\| Parcels.move ((from, to), parcel), resume => e` | nested |
| `\| Ask.ask 0, resume => e` then `\| Ask.ask n, resume => e` | literals and other patterns that can fail (question 2) |
| `\| Courier.quote (_, weight), _ => 0` | `_` for the continuation, as today |

The continuation stays a name or `_` after the comma. A clause still ends
at its first comma outside brackets, so "several arguments" is a tuple or
a record in brackets (question 6).

## 4. How it elaborates

Sugar, in the elaborator, at the place that raises `E-HANDLER` today. The
kernel, the runtime and `docs/core.md` are untouched.

- **One clause, a pattern that can't fail:**
  `| op p, k => body` is `| op x, k => (let p := x; body)` with `x` a name
  the user can't write. The term is the one the hand-written `let` gives,
  up to that binder's name.
- **Several clauses (question 2):** `| op p1, k => b1` … `| op pn, k => bn`
  is `| op x, k => match x with | p1 => b1 | … | pn => bn`: one clause
  term for the eliminator, as today. Clauses for one operation needn't be
  next to each other, but I'd require it (a lint or an error; cheap either
  way) so the order they are tried in is the order read.
- **Continuation names:** each clause names its own continuation. They
  all stand for the one `k`; the elaborator binds each arm's name to it
  (no term is made for the renaming).
- **`match reify`:** the same clauses, and here the pattern goes into the
  `match` that is already built, as a nested pattern. Both forms get the
  same rules, so a handler and the proof about it read alike.
- **Hashes of existing programs can't move:** a name, `_` and `()` take
  the path they take today, unchanged. The build proves this with the
  hash snapshots, and adds a test that the sugared clause and its
  hand-written `let` or `match` check to the same term.
- **Speed:** the same as the hand-written form, which for a handler with
  state isn't the fastest one **[ran]**. `| op (a, b), resume => state =>
  resume v s'` puts the `let` outside `state =>`, and the runtime's state
  loop (`crates/rt/src/fusion.rs`, `StateFusion::clause`) only sees a
  clause that is a function of the state at once, so the handler is "left:
  no clause of it resumes last". `| op p, resume => state => let (a, b) :=
  p …` is a loop. The hand-written `let` before `state =>` was already
  left so before this change.

## 5. Design questions

### 5.1 Patterns that can fail

- **A. Only patterns that can't fail** (as `let`): one clause per
  operation; `| ask 0, k` is refused with a message like
  `E-LET-REFUTABLE`'s, saying to `match` inside the clause.
- **B. Several clauses for one operation, tried in order** (as `match`
  arms and function clauses). A missing case is an error at check time,
  `E-NONEXHAUSTIVE`, worded for clauses: "no clause for `quote` matches
  `(_, Succ _)`", with the fix `| Courier.quote (_, Succ _), resume => ?`.
  A clause no value can reach is reported as an unreachable `match` arm
  is (a warning, `W-REDUNDANT` or `W-UNREACHABLE` **[source]**), except
  that `E-DUPLICATE` ("two clauses for `ask`") stays an error where an
  earlier clause's argument is a name or `_`: that is today's mistake of
  writing an operation twice, and it shouldn't soften to a warning.

Nothing is ever passed on to an outer handler because no clause matched:
a handler that removes an ability answers every operation (as
[partial-handlers.md](partial-handlers.md) leaves it), and a miss is a
check-time error, never a run-time one.

**Recommendation: B**, built as a second step after A's part. Fakes and
simulators, the main use of handlers in a service's tests, are tables of
"for this input, answer that", and B lets them be written as tables.
Unison and OCaml 5 both allow it (from memory, not checked for this
note). A alone is still worth having and is what the earlier decision
already covers.

### 5.2 Repeated names (SW-5918)

Two cases. `| ask n, n => …` (the continuation repeats a pattern's name)
checks today with only a hint; `| door (a, a), k` would be new.

- The continuation repeating a name of the pattern: **refuse**,
  `E-PATTERN-REPEAT`: "`n` is written twice in this handler clause; the
  second is the continuation". No other meaning is possible. This is
  SW-5918's handler half, done here.
- A name twice inside the pattern: **as the place it sugars to**. Under A
  it is a `let`, so `E-PATTERN-REPEAT` with `let`'s wording ("can't
  fail"). Under B it is an arm, where a repeat means the two are equal
  ([equality-patterns.md](equality-patterns.md)), and the clause can then
  fail like any other.

**Recommendation:** as above. Shadowing needs nothing new: `L-SHADOW`
already walks a clause's pattern **[source]**, and `L-UNUSED-PATTERN`
should report an unused name in it as it does in the `let` (to be
confirmed by a test).

### 5.3 Dependent operations

An operation's result type may mention its argument (`pick: (b: Bool) →
{Pick} Reply b`), and then `resume`'s parameter type does too. Matching
on the argument inside the clause refines it today **[ran]**: in the
`True` arm `resume 1` checks, in the `False` arm `resume "x"`. Since the
sugar is that `match`, the pattern form refines the same way, with
nothing to design. A test pins it.

### 5.4 The `return` clause

`| return (result, log) => …` is a parse error today; the result is a
name or `_`. Allowing a pattern (one that can't fail) is the same sugar,
but it changes the grammar, so both formatters' parsers and the
self-hosted tree (`ReturnClause … (name: Word)`) change with it.

**Recommendation: not now.** No sample asked for it. A ticket if Matt
wants the two clause kinds to match.

### 5.5 Several arguments

`quote: Text → Weight → {Courier} Nat` is `E-ABILITY` today: an operation
takes one argument. With patterns, the tuple or record is written the
same at the call, in the type and in the clause, and a record gives the
arguments names: `| Courier.quote { postcode, weight }, resume`.

**Recommendation: leave operations at one argument.** Curried operations
would touch the ability's signature type, the eliminator's clause shape
and partial application of an operation; that is its own design, and
patterns remove most of the reason for it.

### 5.6 Formatters and docs

- **Rust formatter:** nothing; it prints these already. A snapshot or two.
- **Self-hosted formatter:** nothing. It reads the same grammar already,
  and `handle` is outside its proved slices before and after: no
  construct moves into or out of a slice.
- **`docs/syntax.md`:** line 446 becomes true. Add the kinds of pattern,
  and under B the several-clauses rule and its two errors. The summary
  table's row (`| op x, k => …`) gets `p`.
- **Guide:** a paragraph and a checked example in `docs/guide/08-abilities.md`
  (a fake that answers by pattern); `docs/guide/12-write-a-service.md` if
  it has a clause that takes a tuple apart.
- **Codes:** `docs/codes/E-HANDLER.md` loses nothing (the message
  "a clause's argument is a name, `_` or `()`" goes away; missing clauses
  stay). `E-PATTERN-REPEAT`'s page gains the handler case.
- **Samples:** `docs/proposals/microservices/layered.sw` and `parcels.sw`
  use the new form; [microservices.md](microservices.md)'s gap table row
  is struck.

### 5.7 What stays refused

| Written | Message |
|---|---|
| `\| op a, b, k => …` | `E-PARSE`, as today: "an operation takes one argument; bracket a tuple: `(a, b)`" |
| `\| op Some x, k => …` | a parse error, as for a lambda parameter: bracket the constructor |
| `\| op p, (k, j) => …` | `E-PARSE`: the continuation is a name or `_` |
| `\| op p if c, k => …` | a parse error: no guards in clauses. With B a guard would be natural, but where it goes (`\| op p, k if c =>`?) is its own syntax question; `if` inside the body does the job |
| a pattern that can fail, under A | "this pattern can fail, and a clause must answer every `quote`: `match` inside the clause" |
| a missing case, under B | `E-NONEXHAUSTIVE`, worded for clauses (§5.1) |
| `ask: A → B → {Ask} C` | `E-ABILITY`, as today |
| `\| return (a, b) => …` | `E-PARSE`, as today (§5.4) |

## 6. Tests the build carries

- Accept: one example file with a tuple, record, constructor, nested and
  (B) literal clauses, run, with the same handler in hand-written form
  and a test that both give the same results; the dependent operation of
  §5.3; a `match reify` proof with a pattern clause.
- Reject: a missing case; an unreachable clause; a repeated name (both
  kinds); under A a pattern that can fail.
- The sugared and hand-written clauses check to the same term.
- Hash snapshots unchanged for everything that exists.

## 7. Plan and estimate

**[estimated]**, in agent minutes, from the equality-patterns and
equality-patterns stages' estimates (20 to 35 minutes each; this repo's
estimates have run about three times high).

| Step | What | Model | Minutes |
|---|---|---|---|
| 1 | Patterns that can't fail in `handle` and `match reify`; the continuation-repeat error (SW-5918's handler half); tests; `docs/syntax.md`, the guide, the samples | Opus (core language) | 25 |
| 2 | Several clauses in order, coverage and unreachable reports worded for clauses, repeats as equality, `E-DUPLICATE` kept for a clause after a catch-all; docs | Opus | 35 |

No kernel, runtime or formatter work in either.

## 8. Questions for Matt

1. **Patterns that can't fail in a clause's argument (tuple, record,
   one-constructor, nested) are covered by the declaration-syntax
   decision and the syntax page, so build them as a fix, with no new
   decision?** [rec: yes]
2. **Patterns that can fail: several clauses for one operation, tried in
   order, a missing case an error at check time as for `match`?**
   [rec: yes, as step 2; the alternative is to refuse them and `match`
   inside the clause]
3. **Repeated names: the continuation repeating a pattern's name is an
   error (`E-PATTERN-REPEAT`); a name twice inside the pattern means what
   it means where it sugars to (an error in a clause that can't fail,
   equality under question 2)?** [rec: yes]
4. **`match reify` clauses take the same patterns under the same rules?**
   [rec: yes]
5. **A pattern in the `return` clause too?** [rec: not now; a ticket]
6. **Operations with several arguments (`A → B → {Ab} C`)?** [rec: no;
   a tuple or a record with a pattern covers it]

## Appendix A: the probes

Loose files checked with a release binary of a lane branched from
`fee023aa33`; each result is quoted in §2.

| Probe | What it has |
|---|---|
| p1 | `\| Courier.quote (postcode, weight), resume => resume weight` |
| p2 | `\| Courier.quote postcode, weight, resume => …` |
| p3 | two clauses for `ask`, `0` then `n` |
| p4 | one clause, `\| Ask.ask 0, resume => …` |
| p5 | `\| Ask.ask n, n => n 1` and `\| Ask.tell (), resume => …`; `check` and `lint` |
| p6 | `\| return (a, b) => a` |
| p7 | `ask: Nat → Text → {Ask} Nat` |
| p8 | the hand-written forms: `let (postcode, weight) := parcel`, and `match parcel with` |
| p9 | `pick: (b: Bool) → {Pick} Reply b`, the clause matching on `b` |
| p11 | `stitchwort fmt` on tuple, record and constructor clauses |
| p13 | a `match` on the argument missing `None` |

Not run: the self-hosted formatter (read in its source only), and
`match reify` with a pattern clause (its refusal is read in `reify.rs`).
