# Row order: abilities that only stop come first

Status: built (SW-8067), 24 December 2026. The two decisions at the end
were made by the orchestrator, not by Matt. Follows SW-8045
(`docs/reviews/SW-8045/`) and sits beside `row-tail-order.md` (SW-7986).

## The problem

A row is an ordered list in the kernel. A written row is sorted when it is
read (the library's abilities first, then by full name), and an open row
keeps its written abilities first and its tail after. So a service
declared in `{Throw ApiError, Fail, State Nat}` is `[Fail, State, Throw]`,
and the same abilities reached through Http's `{Throw ApiError, Fail | e}`
are `[Fail, Throw, State]`. Programs never notice: the elaborator moves a
computation from one order to the other. Proofs do: round a handler that
decides something (`if … then Http.refuse …`) the move stays in the goal,
and a lemma about the handler no longer fits its route (SW-8045). In the
trial that cost each route a proof written in place.

## The rule

**An ability none of whose operations can be resumed sorts before every
other ability.** The sort key of a written row becomes (resumable or not,
library or not, full name) where it is (library or not, full name) today.
Nothing a user writes changes.

**How the compiler knows.** It computes it from the declaration: every
operation's result type is a type with no constructors, such as the
library's `Empty` (and there is at least one operation). That is read
from the kernel's own record of the type, once, where the ability is
declared (`Elaborator::some_operation_resumes`, `crates/elab/src/lib.rs`),
and kept with the declaration (`effects::RowOrder`); no name is compared.
In the library it picks `Fail`, `Throw` and `Abort`; not `Each`,
whose `fork` resumes. A user's own `Abort`-like ability gets the same
place with nothing to write, and a library's row `{Quit, Fail | e}` over a
user's ability fits the same way.

**Why this property and not another.** It is the one that the prefixes
have in common. Of the open rows in the library's signatures, the ones
that name two abilities before the tail are `{Throw ApiError, Fail | e}`
(25 signatures) and Net's `{Net, Clock, Entropy, Fail | e}` (14); the
others name one. And it is where the pain is: a handler stops being a
plain value, and its moves stop computing away, when it may refuse.

**The edges** (`examples/reject/row-order-stopping-first.sw` prints a row
holding one of each). The result type is taken as the kernel computes it
with the ability's parameters and the operation's argument unknown:

- an alias (`def Never: Type := Empty`) counts, and so does a user's own
  empty type (`type Nothing: Type`);
- an `opaque def` that is `Empty` inside does not: its body is hidden
  from every reader, its own file included, so no one could see why the
  ability sorted first. An abstract type has constructors, which the
  kernel keeps whoever asks, so it doesn't count either;
- a type that has constructors and no values (`Fin 0`) does not: the
  rule looks at constructors, not at whether a value can be made;
- `ability Odd (t: Type) where odd: () → {Odd t} t` does not, at `Empty`
  or anywhere: an ability sorts in one place whatever its arguments.
  `Throw err` does, since its result doesn't mention `err`;
- an ability and a row that uses it in one file, the use written above
  the declaration or below it: the same order, since the declaration is
  checked before anything that names it.

The answer never depends on who is looking, because it is computed once
and stored: the check cache's entry for the declaration holds it, and a
declaration read from the cache, from source or in the editor is the
same record (`an_ability_read_from_the_cache_sorts_where_it_did`).

**Where the key is read** (for review): `effects.rs`, three sorts, all
by `AbilityInfo::order`: a written row (`labels.sort_by` where a row
expression is read), a row born sorted in the second check
(`sort_by_key` in `row_with`'s caller) and `rows_out_of_order`. Written
and read in `cache/rows.rs` (the `Codec`), printed in `cache/dump.rs`,
and part of the smart cache's answer about an ability in
`cache/shadow.rs`. Two messages read its name (`Std.Parse`,
`Std.Files`, and `Std.Throw` for the note on two `Throw`s in one row).

## The alternatives

- **An attribute on the declaration** (`@[first] ability Fail where …`).
  The same effect for the library, but a user must know to write it, any
  ability can claim it, and two that do are back to names. Worth having
  only if the computed rule proves too narrow.
- **The library's own prefix order** (sort a row the way the library
  function it is passed to wrote its prefix). A written row isn't read at
  a call: it is a type on a declaration, used by many callers.
- **Names** (`Std.Fail`, `Std.Throw`). The experiment in SW-8045 did this.
  Ruled out: text, and nothing for a user's ability.

## What it does not fix, and the general rule

No sort order makes every prefix fit. `{A, B | e}` meets a written row
with no move exactly when `A` and `B` sort before everything in `e`. This
rule makes that true for the stopping abilities over any tail without
one. Still moved after it:

1. a tail that itself holds a stopping ability sorting before the
   prefix's (`{Throw ApiError, Fail | e}` with `Abort` in `e`);
2. every prefix of a resumable ability (`State.run`'s `{State s | e}`
   under `Env`, `Sql`'s, `Net`'s four). SW-7986 covers these where the
   row is inferred; a written row is still moved.

The rule that would end it for every library is not about order: make
two moves in a row one move, and a move to the same order no move
(`translate m₂ (translate m₁ c)` is `translate (m₂ ∘ m₁) c`; the identity
is `c`), where the evaluator meets a move round a stuck computation. The
SW-8045 goal, moved there, back and there again, would then be the
lemma's single move. That is a change to how terms compute, with a paper
and a kernel review of its own; I haven't costed it. I recommend this
rule now, because it removes the case the service work hits daily, and
the fusion rule only if case 1 or 2 turns up in a real proof.

## With SW-7986 and SW-8055

SW-7986 sorts an inferred tail by the same key (`AbilityInfo::order`), so
it follows the new order with no change of its own: one definition of
the key, read in three places in `effects.rs`. SW-8055 stops a tail from
standing for an ability its row already names (`{Fail | e}` with `Fail`
in `e`). They pull the same way: with `Fail` taken out of `e`, and
`Fail` first, `Fail.toResult (() => …)` inside a function in `{Env,
Fail}` has `[Fail, Env]` on both sides and nothing to move. Neither needs
the other to land first.

## What a reader sees

Rows print in kernel order, so goals, hover and messages show
`{Fail, Throw ApiError, State Nat}` where they showed `{Fail, State Nat,
Throw ApiError}`; source and generated docs keep the order written. The
"moved to a row in another order" note of SW-8045 stays for the cases
above, and its reject example now has `Abort` in the service's row
(`examples/reject/moved-rows-print-alike.sw`); without it the example
checks (`examples/accept/handler-lemma-fits-its-route.sw`). Chapter 13
and `Http.RouteLaws` say a handler's lemma is its route's proof.

## Cost

The terms change of every declaration whose row holds a resumable
ability that sorts before `Fail` or `Throw` today (`Clock`, `Each`,
`Emit`, `Env` and `Entropy` before both; `Files`, `IO`, `Net`, `Parse`,
`Sql` and `State` before `Throw`): hashes move widely, and the check
cache's row entry gains the new field (format 60). The declarations
that move are those with such a row somewhere in their terms: functions
and theorems over a service or a handler with state (`Http` with
`State`, `Sql`, `Net`, `Clock`), parsers that may fail (`{Parse t,
Fail}`), and `main`s in `{IO, Fail}`. A declaration whose rows hold only
stopping abilities, or none, keeps its terms.

**Measured** (24 December): the 23 library files whose rows name a
stopping ability beside another check. The trial's `Rules.sw` as on main
checks unchanged; with `respondSteps` proved from one lemma per handler
(`docs/reviews/SW-8045/rules-by-handler-lemmas.sw.txt`) it checks too,
286 lines against 284 on main at batch 44, each route's proof one line, and the compiler
before the change refuses it at the first route. Not measured: the whole
library, the applications, the hash snapshots (the batch records them).

## Decisions

Both the orchestrator's calls, 24 December 2026, not Matt's:

1. Sort abilities whose operations all return a type with no
   constructors first, computed from the declaration, with no attribute
   and no new syntax: yes.
2. Leave the general rule (joining moves) unbuilt until one of the two
   remaining cases turns up in a real proof: yes.
