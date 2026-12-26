# Review of lane/SW-8590 (72d89b7f55): can a false bound on `f.time` still be proved?

Fable, 26 Dec 2026. Read only; nothing built, no test suites; about 130 one-off probes with the
worktree's own compiler (`target/release/stitchwort`, `STITCHWORT_STD_DIR` its std, `STITCHWORT_JOBS=2`).

## Verdict

**Merge it**: every one of the eight mended ways, and every variant of them I tried (about 120
shapes), is now charged at least what the machine copies, and nothing I found is made worse by the
branch. **`f.time` is still not right after it**: two further ways to a false bound are confirmed
below, both accepted by `byComputing` with exit 0. Both are also accepted by main's compiler
(`~/repos/mdr/stitchwort/target/release/stitchwort`, built 25 Dec), so they predate the lane and are
not regressions of it.

## Confirmed faults

### A. A `let` made by `set`/`push`, used in a lifted `match` and again after it (consume.rs)

The smallest program (`/private/tmp/claude-550/s/318779087158/scratchpad/review-8590/p/fault1.sw`):

```
def kept (a: Array Nat) (o: Option Nat): Nat :=
  let b := a.set 0 5
  let r := match o with
    | Some k => (b.push k).size
    | None => 0
  r + b.size

theorem keptIsCheap: kept.time (Array.replicate (count := 30000) 0) (Some 1) ≤ 100 := byComputing
```

- `check` accepts the theorem, exit 0, no `W-ARRAY-COPY`.
- `kept.time (mk n) (Some n)` is **7** at n = 1,000 and at n = 3,000.
- `run --machine --profile`: **array copies: 1 (30,000 elements)**; 1 of n at every size tried.

It multiplies. With the `match` in a fold's callback
(`/private/tmp/claude-550/s/318779087158/scratchpad/review-8590/p/fault2.sw`):

```
def perItem (a: Array Nat) (xs: List Nat): Nat :=
  let b := a.push 5
  xs.foldLeft 0 (acc x =>
    let c := match x with
      | Zero => b
      | Succ k => b
    acc + (c.set 0 x).size)

theorem perItemIsCheap: perItem.time (Array.replicate (count := 30000) 0) [1, 2, 3, 4, 5] ≤ 100 := byComputing
```

- accepted; `perItem.time` is **28** at 1,000 and at 3,000 items;
- the machine makes **5 copies, 150,005 elements**: one per list element, so the true cost is
  `xs.length × a.size` and the bound proved is constant in `a.size`.

What it takes (measured, time at n = 1,000 / machine's copies):

| shape | f.time | machine |
|---|---|---|
| `let b := a.set 0 5`, `match` arm `(b.push k).size`, then `b.size` (L1) | 7 | 1 |
| the same with the `match` as an operand of `+` (V5) | 7 | 1 |
| arm calls a user function that changes `b` (V4) | 8 | 1 |
| later use is another change, `(b.push 9).size` (V6) | 8 | 1 |
| `let b := a.push 1`, arm `b.set 0 k`, later `b.push r` (V11) | 7 | 1 |
| `let b := a.set 0 5; let c := b.push 1`, arm changes `c`, `c.size` after (MJ) | 9 | 1 |
| `let b := if … then a.set 0 5 else a.push 1` (MG) | 11 | 1 |
| arm returns `b.push k` or `b`, result and `b` both used after (ML) | 6 | 1 |
| in a fold's lambda, arm `(b.push x).size`, 3 elements (V12) | 20 | 3 |
| arm returns `b`, lambda changes the result, 5 elements (KB4) | 28 | 5 |

Not reached (charged, I think by a side effect and not by design): the `let` made by a user function
(`bump a`, `bumpR a 2`, `hide a 3`), `Array.modify`, `Array.replicate`, `xs.toArray`, a field read,
`getOr`, a record update, a local `def` that uses the `let` (run twins).

Cause, as far as I can tell without building: the `match` is lifted to a helper (`kept.%match1 a o b`).
`Elaborator::analyse` (consume.rs about 1197) reads the helper's run body only when
`match_run_body` holds, that is when every `let` the kernel body re-creates is a field read or a
reading native. A `set` or `push` isn't, so the kernel body is analysed, where `b` is a private
re-creation (`a.set 0 5` again, fresh) and the helper's change of it is in place and relies only on
`a`; the summary then says nothing about parameter `b`. The runtime runs the run body, where `b` is
the caller's `b`, still held by the caller. With a user function as the `let`'s value the caller's
earlier plain use of `a` happens to make the hand-over of `a` a copy, which is why those are charged.
The comment on `match_run_body` says the kernel body is "coarser"; it is cheaper, the wrong side.

### B. An array's list taken by pattern costs nothing (time.rs)

`/private/tmp/claude-550/s/318779087158/scratchpad/review-8590/p/fault3.sw`:

```
def first (a: Array Nat): Nat := match a with
  | { toList } => (match toList with
    | [x, ..rest] => x
    | [] => 0)

def firsts (a: Array Nat): (k: Nat) → Nat
  | Zero => 0
  | Succ j => first a + firsts a j

theorem firstsIsCheap: firsts.time (Array.replicate (count := 200000) 0) 300 ≤ 1000 := byComputing
```

- accepted; `firsts.time a 300` is **901** for 2,000 and for 200,000 items; `first.time` is 1 at
  every size, where `a.toList` (the same read) is charged `size + 2` (probe M3: 1,002 and 3,002).
- The machine: `--machine --profile` reports **1.476 s in the program**, all in `firsts` (302 calls);
  the same loop with `a.getOr 0 0` runs in 0.16 s in all. Each call copies the 200,000 items into a
  list: 60 million cells against a bound of 1,000. No array copy is counted, since it is a list that
  is built.
- docs/syntax.md promises it: "reading its list back (`array.toList`) copy the list, so each costs
  its length plus 1".

Cause: `Walk::cost` charges `Term::Proj(Array, 0, _)` and `Term::Ctor(Array, …)` (time.rs about
2872), but a `Term::Case` on an `Array` in the case tree (`Walk::tree`, about 2469) only checks
`not_bytes` and charges nothing. A user's own `def myToList (a) := match a with | { toList } =>
toList` is the same (probe M2: 2 at every size). Not from this branch.

## On the wrong side, not reached

- **Sites are one table keyed by (span, callee) for every definition** (`consume_group`, about
  1058; `consume_verdicts` reads `sites.get(&(site, callee))` whoever asks). A native change is
  charged 1 when the entry is non-empty and all in place. So a walker whose own analysis gave that
  site no verdict (it relies on "no verdict is a copy") is charged 1 if any other definition with the
  same span gave an in-place one. Definitions that share spans exist: a lifted helper and its
  parent (re-created `let`s), `f` and `f.%step`, `owner.f` and `owner.f%run`, an instance's method
  walked from a caller, and `f.time` itself. Fault A may be partly this. I found no second program.
- **A use is found by its term's address** (`ptr(t)`; `o.ptr == at` in `last_use`, `dropped`,
  `items_held`). If one `Rc` node ever stands at two places in a leaf, the second use is skipped as
  "this one". Chained comparisons bind a non-name middle once and parameter defaults pass the
  variable (probes Q1 to Q5 are right), so I found no sugar that does it.
- **`Summary::opaque()` has no `consumes`**, so a caller is charged nothing. Right only while every
  change inside an opaque definition is itself a copy (`owning` false) or the definition changes
  nothing. Holds for the unsettled group and the not-analysable cases I could think of.
- **`split_roots` with no entry** (the author's b): answers "relies on nothing". Fed by
  `split_ctor` (every unerased field) and `split_result` (the first step of every source, `None` if a
  source is the whole result or in the items). A field with no source must be fresh in the callee;
  constants and shared parts do come as sources (probes S1 to S9: all charged). Right today, by the
  completeness of `Res::From`, with no test.
- **An out-of-range `set`, or a `pop` of an empty array, on a shared array**: charged a copy, and if
  the native returns the same buffer the later "last use" change is the one that copies. The sums
  balance (each such charge makes at most one later copy). Not probed.
- **A constant's first computation is outside every `f.time`** and **a number operation is one call
  whatever the number's size** (`Nat.pow 2 n * Nat.pow 2 n` is charged for `pow`'s calls and 1 for
  the product). Both are what docs/syntax.md says, so not faults, but a reader of "bounds what the
  program does" should know. `Text.append` with an empty left text is the documented exception
  (syntax.md line 2266).

## What each verdict says when it doesn't know

Dear = charges a copy or refuses a time; cheap = may undercharge.

| function (consume.rs unless said) | when it doesn't know | side |
|---|---|---|
| `Walk::verdicts` (time.rs) | a callee's `consumes` entry with no verdict: adds `NotOwned` | dear |
| the native charge (time.rs about 3408) | 1 only if verdicts non-empty and all in place; empty: `Array.set.time`, a copy | dear, but see the shared table |
| `consume_verdicts` | `site` None: empty; group busy: whatever is in the table | dear for natives |
| `consume_group` | budget out: error, nothing kept; not settled in 8 rounds twice: opaque, analysed owning nothing | dear |
| `consume_summary` / `summary_so_far` | not analysable, or error: `opaque` (no consumes, result `Unknown`, hands nothing) | dear for results and callbacks; cheap for `consumes`, see above |
| `analyse`'s choice of body | helper whose re-created `let`s aren't all cheap: the kernel body | **cheap: fault A** |
| `judge` | `_ =>`, nesting, under-applied or over-applied call, glue, unknown head: `Err(NotOwned)`; a callback's result: `UnknownCallback` | dear |
| `judge`, `Res::Fresh` and `result_holds_nothing` | relies on nothing | cheap if a summary is wrong; none found |
| `holds_nothing` | `_ => false`; a function type, a type variable, an earlier field | dear |
| `fresh_native` + `items_hold_nothing` | items may hold arrays: falls to the definition's summary | dear |
| `owned`, `owned_at` | nesting: `NotOwned`; `Split` with no entry at the step: nothing relied on | dear; cheap for `Split` (b) |
| `last_use` | change's occurrence not found: no other-arm or pair exception applies, every use counts; `Read` with no end: later | dear |
| `end` | term not ordered: ends before everything | dear |
| `dropped` | not a variable, change not found, in a lambda: none dropped; a `let` not owned isn't looked at | dear; the author's a is right, since the `let`'s value is a use in the leaf that is in no other arm (probe A1: charged) |
| `surely_unread` / `only_handed_on` | native, short body, unplaced mention: `None`, "read" | dear |
| `surely_read` / `reads` | past 10,000 terms, nesting, a lambda, `_ =>`: false, "held" | dear |
| `named_by` | a `Result` or `Shared` source: every parameter | dear |
| `tail_result` | judgement failed: `Unknown`, or `Shared` at the field | dear |
| `record` | a root that is a part, shared, a result, or a path that doesn't fit: a copy | dear |
| `function_value` | no span or not analysable: no verdict (then `Walk::verdicts` adds one) | dear |
| `disjoint`, `is_field_path`, `is_variable_or_field` | `_ => false` | dear |
| `order`'s `_ => {}` | only forms with no run-time variable (`Sort`, `Pi`, `Data`, `Def`, literals) | none |
| `Walk::tree` (time.rs), `Case` on `Array` | charges nothing | **cheap: fault B** |
| check cache | `FORMAT` 62 is in every digest; summaries are made on demand from kernel bodies | not a route I could find |

## Checked and found right (probes; time at 1,000 and 3,000 items against the machine's copies)

- Lets: a read in a `let` before the change, an alias `let b := a`, a pair holding the array twice,
  a record or constructor literal split by field, a constant in a field or behind a function, a
  callee placing one argument at two fields or two list items (`dup`, `List.replicate`, `flatMap`,
  `map` with a captured array), nested arrays read by `getOr`, `toList` or pattern.
- Function values: aliases (`def alias := bump`, with and without leading arguments, an alias of an
  alias, `∘`), a lambda definition, a function returned from a function, partial applications as a
  fold's step. Stored or chosen functions (`let f := bump`, in an `Option`, from an `if`) have no
  time (`E-NO-TIME`).
- Unread parameters (`surely_unread` against `dead_params`): bare, as a field, the whole record,
  with `let`s in the callee, through a two-function ring, with the callee also used as a value.
  All 0 copies where charged 0.
- Dropped parameters (a): charged where held, 0 copies where charged 0.
- Rings of 7, 9 and 13 functions handing on a record: the same exact time (1,033) and 0 copies;
  with the record used afterwards, charged the copy.
- `decreasing` definitions, local definitions that use or change a captured array or an owner's
  `let` (charged at least the machine's), `let … else`, `let x <- option`.
- Abilities (d): a `{Fail}` definition is charged a copy after every step that may fail, the machine
  makes none; a pure definition that runs `State.exec` or `Fail.toOption` has no time.
- Optimiser (c): sinking of constructors, record take-apart, borrowed and lent parameters,
  specialisation, hoisting (only signature maps) by their module docs and the probes above: none
  held an array longer than the analysis thought. Fault A is the one place where what is analysed
  (kernel body) and what runs (run body) differ.
- Natives (e): array natives are the nine with `@[nativeTime]`; text and number natives are timed by
  their list definitions, which grow with size (`Text.length.time` is the length plus 4 where the native is
  one step): dear. `Bytes` has no times.
- Another `f.time`: a program can't declare `def f.time` (`E-PARSE`) or reopen `f` as a namespace in
  the same file.

## Not looked at

- The author's f in full: `lambda_result` and `named_round` past 8 rounds, `named_by` with a shared
  part (read, not probed). `follow`, `meet`, `place`, `items_held`, `holder_gone`,
  `second_of_pair`, `alias_holds_nothing`, `callee_drops`, `passed_to`, `handed`: read in part only.
- Native code's copies (`run` without `--machine` has no counter), `--js`, `--optimize`.
- `@[time]` declared times, quotients (`Map`, `Set`), `f.failTime`, `M.cost`, `copy_helpers`.
- Instance methods and `method_cost`'s new typed retry; a second file whose namespace is `f`.
- A handler whose resumption is kept or called twice (no time exists for such a definition, so I
  took the author's reading).
- The reference counter and the cost audit, and whether fault A's programs fail the audit.
- Why exactly a user function as the `let`'s value is charged in fault A's shape: if it is the
  side effect I think it is, a change that makes `Kind::Plain` uses more exact would open it.

Probe files: `/private/tmp/claude-550/s/318779087158/scratchpad/review-8590/*.sw` (cases marked
`-- CASE Name`), run by `/private/tmp/claude-550/s/318779087158/scratchpad/review-8590/probe.sh FILE [Name…]`.
