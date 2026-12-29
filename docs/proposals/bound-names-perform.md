# A bound name is judged by its own type

**Status:** built, 26 December 2026 (SW-8531, SW-8527); [§8](#8-as-built)
says how it differs from what was proposed. The rest was read against
`lane/SW-8527` at `ddce21d6b5`, before anything was built; line numbers are of
that commit, in `crates/elab/src/effects.rs` unless a file is named.

How claims are marked:

- **[measured]**: from a run of the release binary, of the base or of the
  base with a temporary trace that also read the bound names' types and
  changed no answer;
- **[read]**: from the code;
- **[estimated]**: my judgement.

## What goes to Matt

Nothing. The proposal needs no kernel change and no new syntax, and I found
no program accepted now that it would refuse. That last part is tried on 77
programs and argued in [§3.4](#34-why-nothing-accepted-now-is-refused); it
isn't proved for every program. Whether a call left unrun in a place that
takes any type should run there, or warn, is a question about the documented
rule, not about names: D4240 (SW-8576).

## 1. The problem

These two programs differ only in a name the author made up:

```
type Box = | MkBox (run: () → {Ask} Nat)

def t (b: Box): {Ask} Nat := 1 + (match b with | MkBox ask  => ask())    -- accepted
def t (b: Box): {Ask} Nat := 1 + (match b with | MkBox zork => zork())   -- E-ABILITY
```

Both are correct. Before checking `1 + (…)`, the elaborator asks whether the
bracket performs anything, since then it has to run first. That question is
answered by a walk over the syntax. The walk goes into the arm without
putting `zork` in scope, finds nothing called `zork`, and says "performs
nothing". For `ask` it finds the operation `Ask.ask`, which has nothing to do
with the arm's `ask`, and gives the right answer by accident.

Of 32 correct programs (`crates/driver/tests/elaboration/bound_performers.rs`),
27 are refused under a fresh name and accepted under a shared one
[measured]. The name can be bound by an arm, a `let`, a lambda or a local
`def`.

**The second symptom.** The accident also goes the other way: a bound
function that performs nothing, named as an operation, is judged to perform.
The program is still accepted, by the other route, with a different term. In
`Std.Sql.Mixture.turnSound` an arm binds `next`. When the library's `Parse`
files are loaded, `next` is also `Parse.next`, so the match is checked as a
computation, against the unfolded goal, and the theorem's hash changes.
Loaded lazily, without `Parse`, it has another hash [measured, SW-8527]. So
one theorem has two hashes, depending on what else is loaded.

An outer local of the same name misleads the walk too: with a parameter
`zork: Nat` around the match above, the arm's `zork` is judged by the
parameter's type, and even the name `ask` is then refused [measured].

## 2. How it is judged now

`may_perform_at` (3839) walks the expression and answers yes or no.
`performs_only_in_bare_rows` (3805) does the same walk with a flag,
`bare_rows_pure`, that leaves out calls whose row is only a variable
(`xs.map f`, in `{e}`). Together they already give three answers:

| `may_perform_at` | `performs_only_in_bare_rows` | Meaning |
|---|---|---|
| no | | performs nothing |
| yes | yes | **maybe**: try it as plain code first, run it if that doesn't work |
| yes | no | performs: run it |

The walk looks names up in one place, `head_type` (4496): the context, then
the globals. A name that finds nothing counts as performing nothing. So does
a call whose function isn't a name at all (`(if c then f else g) ()`), and a
dot call whose receiver's type can't be read off.

What a wrong answer does at each place that asks [read]:

| Place | A wrong no | A wrong yes |
|---|---|---|
| Pure code: `performing_special` (`check/checking.rs:1552`), `infer_inner` (`check/infer.rs`) | Checked as plain code. Nothing else is tried. | Run at once in the empty row; plain code is never tried. A `match` is checked against the unfolded goal: accepted, another term. This is `turnSound`. |
| An operand or argument in a row: `run_first` (7314), `run_argument` (7335), `op_call` (7757) | Left in place as plain code, and the operation inside is `E-ABILITY`. Nothing else is tried. This is `zork`. | `run_first` tries plain, then runs. The others run it. Accepted, with a `let` around the call. |
| A `let`'s value, a line of a block (`comp_check_in`) | Checked plain. If it ends in a call of a computed function, it is run after all (`plainly_or_run_branches`, 6037); a call by name isn't. | A `let` tries plain, then runs. A line is run. |
| An `if`'s condition, a `match`'s scrutinee (`run_scrutinees`, 5689) | Checked plain; `E-ABILITY`. | `performs_nothing` (6395) tries plain and turns the yes back, but only for a maybe. So `if h: P` with a pure bound function named `ask` is refused [measured]. |
| The end of a block, a branch, an arm | Mostly right: checked against `{Ask} Nat` with the name in scope, where it is asked again. This is why the tail programs are accepted. | Run; accepted. |
| A lambda's own row (`infer_typed_lambda`, `fresh_function_type_in`, `infer_section`) | The lambda gets a plain result type; the operation inside is `E-ABILITY`. | It gets a row, settled as empty when nothing is performed. |
| Messages only: `if_line.rs`, `no_effect.rs`, `left_out.rs` | A less apt note or warning. | The same. |

So a wrong no is final and refuses the program. A wrong yes is mostly
harmless to acceptance but changes the term. A *maybe* is what a careful
place already does with a doubtful call.

## 3. The proposal

Two rules:

1. **A name bound inside the expression is never looked up outside it.** The
   walk keeps the names it has gone past, innermost last, and looks there
   first.
2. **The walk says "no" only when it has judged every call.** A call it can't
   judge is a *maybe*, never a no.

What is known of a bound name decides its answer:

| Known | Answer |
|---|---|
| Its type reaches a computation after the call's arguments | yes (maybe, if the row is only a variable) |
| Its type ends in data, a proposition or a type | no |
| Its type is unknown, or ends in a type variable or an unknown | maybe |

### 3.1 Where the type comes from

All of it is read, not elaborated. `ALIASES` (`note_let`, 3901) already
carries some `let`s' values this way; it grows into the one list of bound
names.

| Bound by | Its type |
|---|---|
| An arm | The constructor's name in the pattern gives the data type, and `ctor_slots` (3454) its fields' types. `MkBox zork` needs nothing else. A field whose type is a parameter (`Some f`) also needs the scrutinee's type, which `dot::receiver_type` reads off for a variable, a call or an annotation. Nested patterns pass types down. |
| `let x := v` | Judged by its value, as a `let` of a lambda or a call is today: `zork()` after `let zork := r.run` is judged as `r.run()`. The change is to allow a field as the value. |
| `v \|> x => …`, `(x => …) v` | The same, with `v` as the value. |
| `(x: T) => …`, `let x: T := v` | `T` as written: arrows are counted, and a row at the end means a computation. A `T` that is only a name (a nickname for a type) is a maybe. |
| A local `def` | Its signature, read the same way. |
| A dot call's receiver, `x.go` | `x`'s type finds the method, as it does for a name in scope. If the type isn't known, maybe. |

### 3.2 When the type isn't known

It is a maybe. In code: such a call answers `!bare_rows_pure`, exactly as a
call in a bare row does. Every place then does what it does for `xs.map f`
today, and the callers don't change.

This also has to hold for calls that have nothing to do with bound names. In

```
1 + (match b with
  | First ask => ask 1                              -- pure
  | Second c => (if c then helper else other) ())   -- performs, can't be judged
```

today's accidental yes for `ask` is what gets the second arm run: under a
fresh name the program is refused [measured]. If the walk judged `ask`
rightly as pure and still said no for the second arm, a program accepted
today would be refused. With rule 2 the second arm is a maybe, and both
names are accepted.

### 3.3 Three ways compared

| | A. Types carried by the walk | B. Ask again once the name is in scope | C. Every bound call is a maybe |
|---|---|---|---|
| How | §3.1 | Elaborate the arm's pattern, ask inside, undo, then choose the route | §3.2, for every call of a bound name |
| Knows the type | In 28 of the 36 calls of arm-bound names seen in `Parse`, `Http`, `Graph`, `Map` and what they load [measured] | Always, also after the match has refined it | Never |
| When it doesn't know | Needs an answer from elsewhere: a no would refuse programs | Doesn't arise | Always the case |
| Terms | As now under a fresh name | As now under a fresh name | A pure call in an operand or an argument gets a `let` around it |
| Cost | A type read per match, `let` and pipe | Patterns elaborated twice at each level; doubles with nesting unless remembered [estimated] | A failed trial where the call does perform |
| Change | The walk | The walk needs a mutable context: about 50 callers change | A few lines |

**Recommended: A, with C for what A can't tell.** C makes it safe and A keeps
it exact. A alone would refuse programs. C alone would accept the same
programs, but would put a needless `let` in terms and try twice where the type
is plain to see. B answers best and costs most, and it asks in the middle of a
question that is meant to be cheap.

### 3.4 Why nothing accepted now is refused

Take a program accepted now, and look at how the answer for one of its
expressions can change:

- **No to maybe.** Plain code is tried first, which is what no does. It
  worked before, so it works again. Some places that run a yes at once
  (`op_call`, a line of a block, `&&`) don't try plain first. They accepted
  every pure program tried here.
- **No to yes.** Only where the type says it performs. As a plain operand it
  was refused; as the end of a block it was asked again with the name in
  scope, and got yes there.
- **Yes to maybe.** Plain first, then today's way. One shortcut to watch: in
  pure code, a plain try that fails with an ability error isn't followed by a
  run (`pure_first`). The run would be in the empty row, where the same
  operation is refused too.
- **Yes to no.** Only where every call has been judged and none performs. The
  expression is then checked exactly as the same program with a fresh name is
  today. This is the step that is argued and sampled, not proved.

Accepted isn't the same as unchanged. A program that ran a call only by the
accident of the name is still accepted, and no longer runs it: *yes to maybe*
takes plain code that fits, and in a place that takes a value of any type a
computation fits ([§8](#8-as-built)). That restores the documented rule
(`docs/syntax.md`, SW-8056), which the same call under a fresh name always
followed.

**Tried on today's compiler.** A global function whose row is only a variable
(`loose`) gets exactly the maybe answer now. Giving the bound name that name
shows what a maybe does, with nothing built. All 77 programs tried are
accepted with it [measured]: 30 of the 32 programs (the other two need a
method, not a function), 10 more that perform or mix (lists of functions,
curried functions, type variables, two arms of which one performs), and 37
that call a pure bound function (in operands, arguments, conditions, lists,
texts, lambdas, folded goals, recursive calls and proofs). One of them,
`if h: P`, is refused today when the name is `ask`.

## 4. The 32 programs

"Now" is the outcome under `ask` / `helper` / a fresh name (for the last two
rows, a shared and a fresh name). With the proposal every program is accepted
under every name. In all 32 the answer is a yes read from a type or a value,
the same yes that the name `ask` gets now, and `ask` is accepted in all of
them.

| Programs | Now | Read from |
|---|---|---|
| Arm: at the end of the body; inside a handled function; passed to `twice` | ok / ok / ok | not needed |
| Arm: operand, both operands, argument, `let` value, scrutinee, `if` condition, list, tuple, record, dot receiver, piped, in a handled operand, a block with a `let`, a tuple then `.fst` (14 programs) | ok / ok / `E-ABILITY` | the constructor's field [measured by the trace] |
| Arm: `Some (MkBox x)` | ok / ok / `E-ABILITY` | the inner constructor's field [measured by the trace] |
| `let`: at the end of the body; of a lambda | ok / ok / ok | the value, as today |
| `let` of a field: operand, `let` value, argument (3) | ok / ok / `E-ABILITY` | the value `r.run` |
| `let { run = x, … } := r` | ok / ok / `E-ABILITY` | `r`'s type [measured by the trace] |
| `r.run \|> x => x()`: operand, `let` value (2) | ok / ok / `E-ABILITY` | the piped value |
| `(x => x()) r.run`, and with `x`'s type written (2) | ok / ok / `E-TYPE-MISMATCH` | the argument |
| `let f := (x: () → {Ask} Nat) => x()`, then `f r.run` | ok / ok / `E-ABILITY` | the written type |
| A local `def` | ok / ok / `E-ABILITY` | its signature |
| Arm: a bound record's method, `x.go` | ok / `E-ABILITY` | the constructor's field, then the method |
| `let x := r`, then `x.go` | ok / `E-ABILITY` | `r`'s type, then the method |

A program with an outer local of the same name, refused under every name now,
is accepted too.

## 5. Cost

**The walk.** The trace read a type for every match scrutinee, `let` value and
piped value it went past:

| Checked from source | Steps of the walk | Names gone past | Types read |
|---|---|---|---|
| `Parse` | 573,514 | 7,017 | 5,710 |
| `Http` | 1,053,358 | 12,613 | 12,084 |
| `Graph` | 620,915 | 6,822 | 6,397 |
| `Map` | 475,695 | 4,842 | 4,688 |
| `Sql/FailuresLaws.sw` | 1,470,401 | 16,936 | 16,252 |

That is about one type read per 100 steps [measured]. Four runs of `Parse`
took 26 to 34 s with no order between trace on and off, so any difference is
below the noise. One read is bounded: `receiver_type` stops at depth 8.

**Trying twice.** Where a call performs and only a maybe is known, the plain
try is wasted. Evaluation steps for one definition of nested matches
[measured]:

| Nesting | Performs: yes / maybe | Pure: no / maybe | A type error, pure: no / maybe |
|---|---|---|---|
| 2 | 3,000 / 3,649 | 1,444 / 1,675 | 527 / 1,251 |
| 4 | 7,314 / 9,033 | 2,211 / 2,696 | 2,273 / 5,133 |
| 8 | 17,992 / 23,627 | 4,215 / 5,482 | 12,717 / 27,425 |
| 12 (10 for the error) | 31,150 / 43,069 | 6,795 / 9,212 | 23,079 / 49,163 |

So a maybe costs up to about 40% more on code that is right, and about twice
as much on code that is wrong. It doesn't double with each level.

**The memo** (`performs_memo.rs`). Its key is the expression, the context, and
flags of which one is `bare_rows_pure`. The three answers fit it as it is. What
changes is what an answer depends on:

- Within one context, an expression always has the same bindings around it, so
  the key still names one answer. The exception is a lambda's body judged by
  the arguments of a call, which differ from call to call. Such a walk must
  not record its answers (`live` false).
- Across the contexts of a block's `let`s, an answer that read a bound name's
  type mustn't be reused. It is noted as a read that matters, as an alias is
  now (`performs_memo::read`). The type may itself have been read through
  another bound name whose type wasn't known in full then and is once that
  name is in the context, so each name keeps those it was read through (its
  *roots*), and a read of it is a read of them (SW-8701; the module doc of
  `bound_names.rs`).
- A type read through an unknown is covered by the stamp that is already kept:
  the answer is dropped when an older unknown is solved.

`STITCHWORT_SHADOW_MEMO=1` checks all three.

## 6. Which hashes could move

- **`Std.Sql.Mixture.turnSound`**: the hash it gets with `Parse` loaded goes
  away, and the lazily loaded one stays. Its arm's type can't be read
  [measured], so it goes the maybe way, in pure code, where the plain try
  keeps the folded goal. A small proof of the same shape has one term under
  all four names [measured].
- **`Std.Sql.Attempts.Mixture.turnSound`**, `Sql.Mixture.turn` and
  `Sql.Attempts.Mixture.turn` also bind `next` and call it. Of the matches
  traced for SW-8527, only `Mixture.turnSound` came out differently
  [measured], so these should stay.
- **Other library code whose bound name is also an operation's.** Found by
  searching the text, so the list may miss some: `Effect.bind`, `bindAlways`,
  `bindIn`, `bindAlwaysIn` and `bindAlwaysDv` (`next`; loaded before `Parse`,
  so they shouldn't move), `Sql.CheckText.Reader.ended` (`add`),
  `Net.twoReceives` (`size`), and tests in `Json`, `Postgres` and `Sql`
  (`read`, `attempt`, `mark`, `stop`, `begun`). They move only if the
  operation's file was loaded when they were checked.
- **A pure bound call in an operand or an argument, in code with a row, whose
  type can't be read**: it gets a `let` around it. In 7 pure programs a maybe
  changed the term in 2, both of this kind [measured]. Seventeen calls
  of arm-bound names in the traced files have a type that can't be read:
  in `Graph.Components`, `List.Filter`, `Map`, `Net`,
  `Parse.ReadsOperators`, and `Sql`'s `Keeps`, `KeepsLaws`, `Failures`,
  `FailuresLaws` and `Totals`. Those in proofs and pure code don't move.
- **Calls of a computed function in an operand** (rule 2), and method calls on
  a bound receiver, for the same reason. Not counted.
- **AoC**: a text search of 813 files finds 28 places where a bound name that
  is also an operation's is called, by file and name: `read` (14), `at` (7),
  `next` (3), `key` (3) and `span` (1). All but one are in files of proofs or
  tests: 2018 day 3 (`Sweep`); 2020 days 3 to 7, 11, 12, 17, 18 and 20; 2021
  days 11 and 16; 2024 days 10 and 23; 2026 days 1, 3, 4, 6 and 9. The one is
  `at` in `Year2026/Day04/Periodicity/Periodicity.sw`.
- **The roguelike**: none.
- **`tools/fmt`**: 36 in 197 files (`read`, `close`, `at`, `next` and a few
  more), nearly all in proofs and tests; `Fmt/Rules.sw` binds `note`.
- **`examples/accept`**: 38 in 1336 files.

**What moved, as built** [measured]. The recorded hashes are of the library
loaded whole. `Std.Sql.Attempts.Mixture.turnSound` had a second hash too, so
the second point above was wrong about it: `turnSound` and its helpers
`%match1`, `%match4` and `%match5`, and `Attempts`' `turnSound` and its
helpers `%match1`, `%match4`, `%match5`, `%match6` and `%match8`, now have the
hash they had loaded lazily. With them move the theorems that use them:
`Sql.Mixture.turnsSound`, `Sql.everyMixtureKeeps`, `Sql.everyMixtureAnswers`,
`Sql.Attempts.Mixture.turnsSound`, `Sql.everyMixtureKeepsThroughFailures` and
`Sql.everyMixtureAnswersThroughFailures`. Both `turn`s and their helpers
stay.

Against batch 73 without this change, 376 of the library's recorded names
move. Printed by both compilers, with the types, all but one (a `data` type,
`Http.Reader.Tracked`, which can't be printed this way):

- 349 have the same term, and use one that moved. The `turnSound`s are
  among them: printed so, the library is loaded lazily, where they already
  had this hash.
- 17 differ only in a lambda's written type, `Bool` where it was `CompIn
  Empty Bool`, say (§8): `Args.helpLines`, `Http.OpenApi.document`,
  `Http.Routes.taking`, `Http.Wire.isHost`, `Sql.CheckText.Rule.code`,
  `Sql.Migrate.Catalogue.read` and `table`, `Sql.Schema.Table.without`,
  `Sql.Table.setGuards`, and helpers of `taking`, `isHost` and
  `Sql.Verify.Seen`'s `plain` and `reached`.
- 9 differ in that and in one more thing: such a lambda's body, no longer
  made as a computation, is `f A` where it was `let x := A; f x`, with `x`
  used once. They are `Http.OpenApi.name`, `List.sumByGet`,
  `Sql.Table.pointing`, `Sql.Verify.Seen.plain` and `reached`, and helpers of
  `name`, `pointing` and `reached`.

So no definition makes other calls, or makes them in another order.
The names that aren't proofs, and that a first version moved, one by one:

- `Http.OpenApi.securedBy`, `Sql.CheckText.fields` and
  `Sql.CheckText.Operand.side` don't move any more. The first two had got the
  annotation `CompIn Empty`, and `side` uses `fields`.
- `Sql.CheckText.Rule.code`: its own lambda `named` had the annotation
  before this change, and has lost it.
- `Sql.Schema.Table.suggestion`: its own term is the same; its helper uses
  `Rule.code`. `Sql.CheckText.Tests.code` uses `suggestion`.
- In `Sql.Migrate`, `Catalogue.suggested` uses `suggestion`.
  `Catalogue.read` uses `suggested`, and its own lambda `isPartition` lost
  the annotation. `schemaOf` uses `read`, `written` uses `schemaOf`,
  `command` uses `written`, and `Tests.commanded` uses `command`; their own
  terms are the same.

The searches read text, so they may miss some. A name found moves its
declaration's hash only if the operation's file was loaded, the operation was
in scope under that name, and the accident changed the term.

## 7. Questions left

1. **Should a bound call whose type says it is pure be a maybe as well?** That
   would close the one step of §3.4 that isn't proved: every place would try
   plain code and then today's way. It costs a needless `let` in terms and the
   second try of §5. *Recommended: no.* A program saved only by that would
   depend on its author having picked an operation's name.
2. **Should rule 2 cover every call that can't be judged, or only those in an
   expression with a bound name?** *Recommended: every one.* The narrow form
   would make the answer for one call depend on its neighbours, which is the
   fault being mended. Covering every one should also accept
   `1 + ((if c then f else g) ())` where `f` and `g` perform, which is refused
   now with `E-TYPE-MISMATCH` [measured].
3. **One change or two?** *Recommended: one lane, two commits.* First the
   maybe (rules 1 and 2, no types), which flips every refused row of the test;
   then the types, which take the needless `let`s out again. Merged together,
   so hashes move once.
4. **What shows that nothing accepted is refused?** *Recommended:* the test's
   refused rows flipped; the 77 programs kept as a second table with a `loose`
   column; a pure and a performing arm-bound function named as an operation,
   for an arm, a `let` and a lambda, each with one hash whether the
   operation's file is loaded or not; both `turnSound`s with one hash lazy and
   eager; and the rolling check of the library, the examples and AoC before
   SW-8531 is closed.

## 8. As built

The names are in `bound_names.rs`: one list for the walk, which also
replaces `ALIASES`. Types are read as §3.1 says. The rest differs in three
ways.

**Plain first is a whole check, not a step at each place.** §3.2 has every
place that runs a yes try a maybe as plain code first. Instead a call that
can't be judged is a *no* in the first check of a declaration, which notes
that it met one, and a *maybe* in the second, which is made only if the first
fails (`further.rs`, SW-8340). So a program the first check accepts was
checked as plain code throughout, whichever place asked. If both checks fail,
the first's errors are shown, which are those of the same program under a
fresh name; but if one says that a computation has no such field, can't be
compared or isn't what the patterns match, as the call was taken to perform
nothing, and the second check ran the call, the second's are (SW-8734,
SW-8762). In the second check plain code is still tried first for a maybe,
at every place that would run it.

**The place decides whether it runs.** Plain code can be *accepted* and mean
something else: where a value of any type will do, a call that can't be
judged passes as the computation itself, and never runs. So whether such a
call runs depends on the place it is written in, and on nothing else: not on
the bound name, on the rest of the declaration, on which check accepts it, or
on what is loaded.

- A place that needs a value runs it: an operand, an interpolation, an
  argument whose parameter has a known type that isn't a computation, a
  scrutinee whose patterns take it apart. So does a line, a `let`'s value and
  the end of a block, as before.
- A place that takes any type leaves it as written: `let _ := …` and any
  scrutinee matched only by names or `_`, an argument whose parameter's type
  is open, a constructor's argument, an item of a list or a tuple.

In the first check this needs one rule. The call is plain code, which fits in
the second kind of place and is refused in the first, so a program that needs
one run goes to the second check. But a value fits where a computation is
expected, as one that performs nothing: in `[E, n].length`, `E` would make the
list one of computations, `n` would be made one too, and `E` would never run,
where `[n, E].length` runs it. So a value is refused where only a call that
can't be judged, left as written, says that a computation goes there
(`value_beside_unrun`): what is beside `E` says that it runs, in either order
(SW-8815). Where the program itself says that computations go there
(`many: List Thunk := [E, n]`), nothing is refused. In the second check, `effects.rs` tells a plain value from
a computation left as written (`Plain`), and runs the latter only for the
first kind of place. Whether an open place takes any type can depend on what
is beside it: the second argument of `same: a → a → a` must be a `Nat` if the
first is, and that of `show` must have an instance. So a call, a constructor
or a literal with a computation in an open place is elaborated once with an
unknown value of an unknown type in each such place, and that is undone
(`Places`): a type that something else settled needs a value.

A literal in an open place is one place at first, and stays as written with the
computation in it where that is accepted: `[E]` in `[[E]].length`, where
nothing beside `E` says what the items are. Where the whole is refused so, it
is elaborated again with the literal's parts as places of the whole
(`Places::nested`), and `E` runs if one needs a value: `[[1], [E]]`,
`[E] == xs`, `[E, n].sort`, `[E, n].length` (SW-8795, SW-8797, SW-8815).

The branches of an `if` or a `match` being run are such places too where its
type is unknown and one of them ends in a literal with `E` in it
(`values_decide`): `if c then [E] else [n]`. If a branch needs a value there,
the branches are checked again with the type that the values have, a list of
numbers, and `E` runs, whichever branch is written first. A call whose result
has a type parameter that an argument's type has too gives its argument back
as far as anyone can tell (`given_back`): `[id E, n]` is as `[E, n]` (SW-9035).
Inside what a call gives back, `[E].reverse`, nothing can run `E`: beside `[n]`
that is refused, in either order, and the error says to run `E` first.

A block that is part of something else, and performs nothing but by `E`, is
plain code in the first check, and there a `let` can hold the computation:
`g (let t := E; run (() => t))`. One whose name is used nowhere can only have
been meant to run: `let r := if c then (let y := E; 5) else 3`. So where `E`
could run, that `let` is refused as plain code (`never_run`), and the second
check runs it, as it is run in a block of the function's own (SW-8151).
`let _ := E` keeps it as written everywhere.

So with a place that only a field is wanted of: `into (E) (v => v.take 1)`
takes a computation as far as types say, and `v.take 1` would run it inside the
lambda. Where `into` takes a function that may perform, that is accepted, and
`E` stays as written. Where it takes a plain one, the whole is refused, and is
elaborated again with `E` run where it is written (SW-8779).

An argument that performs something itself is run as a whole before the call,
whatever its parameter's type. The ends of its branches and blocks are then
ends of a computation being run, and there a call runs, as at the end of any
branch: `konst 1 (if ask() == 3 then E else 2)` runs `E`, and so do
`konst 1 (let y := ask(); if c then E else y)` and
`konst 1 (add (ask()) 2 |> (n => E))`. In `konst (ask()) (if c then E else E)`
the second argument performs nothing else, and stays as written. The first
version refused the former under a name that was accepted before, or left the
call unrun: it asked what the lambda in `(g => g()) f` gives without looking
at `f`, and so found a plain value. What a lambda called in place gives may be
its argument's to say (`computed_call_reaches`).

A type settled only outside the call is not seen, in either check: `let x :=
Some (E)`, for a computed call `E`, keeps the computation, and `x` is refused
later where an `Option Nat` is wanted. It was refused before too.

A lambda's row, worked out before its parameters are known, asked about the
body with the parameters out of scope, and so found a global of the same name
(`fresh_function_type_in`). They are now in scope, with the types of the
arguments where the lambda is called in place.

The same call under two names shows what changed:

```
def named (r: Rec): {Ask} Nat :=
  let _ := (ask => ask()) (pick None r.run)
  ask()

def fresh (r: Rec): {Ask} Nat :=
  let _ := (zork => zork()) (pick None r.run)
  ask()
```

`named` asked twice, by the accident of the name, and `fresh` once. Both now
ask once, as the same call of a computed function does (`docs/syntax.md`,
SW-8056). A program that relied on the name no longer asks.
`bound_performers.rs` holds a table of places and how often each asks.

A method on a name an arm binds is now read with that name's type. So
`rest.all (char => …)` is found to be `List.all`, whose callback may perform,
as the same call on a parameter always was. A lambda with a written parameter
around such a call was made as a computation, so its type said `CompIn Empty
Bool`, which is `Bool` by computation, and a message could show it as `Text →
{_} Bool`. Its body is now tried as plain calls first (`pure_in_bare_rows`),
and one that performs nothing has its result's own type. That counts only if it
leaves the body's row and type decided. Otherwise the row would be taken as
empty while a comparison put aside may still refuse it, and the error would no
longer say that the row was defaulted
(`examples/reject/row-stuck-callback.sw`). It holds for a call
on a parameter too, which had the longer type before this change, so more of
the library's hashes move (§6).

**A name used twice.** A name that several globals share, which only the
types decide between, can't be judged either when it is given arguments.
