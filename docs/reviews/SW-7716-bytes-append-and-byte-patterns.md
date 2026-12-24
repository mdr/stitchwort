# Review of SW-7716: `a ++ b` on `Bytes`, number patterns on a `Byte`, `Bytes.append` in the core

Reviewed: `origin/lane/SW-7716` at d40f3709f6 (base main aedd42a310; the
change is 89a9d3c56b, whose message says "WIP, unfinished and unverified";
0d3f7a8a0d merges main and d40f3709f6 changes no file). Reviewer: Fable,
24 Dec 2026, by probes on the lane's built binary, not by its tests.

## Verdict: don't merge yet: one small must-fix (finding 1)

Nothing unsound, nothing the baseline accepts that the branch refuses, and
no hash that moves: the terms are the ones the written-out forms give, false
statements are refused, all runners agree, and a cache folder written by the
older compiler is read without trouble. What stops it is the brief's own bar
for (d): a match on a list or a pair of bytes with a case missing, the
feature's main use, still names `Byte.%mk` and suggests an arm that doesn't
parse. The fix is a few lines in `missing.rs`. If the orchestrator takes
that as a follow-up instead, nothing else here blocks the merge.

## How it was run

- Binary: a copy of
  `.claude/worktrees/SW-7716/target/x86_64-unknown-linux-musl/release/stitchwort`
  taken at 08:30 (`sw-7716`), with the branch's own std (`git archive
  origin/lane/SW-7716 crates/elab/src/std`, fingerprint `8036eec37123be97`,
  the same as the worktree's).
- Baseline: SW-7923's binary (`sw-7923`, base main 0d1f88726a, with its own
  std). Its change is to groups of functions that are retyped, which no
  probe here has. Plain main's binary didn't exist when it was needed.
- `STITCHWORT_JOBS=2 nice -n 19 sw-7716 check --cache-dir C FILE`, then
  `run`, `run --machine`, `run --js`, `run --native`, `run --reference` and
  `test`. One cache folder per binary, except the shared one in (c).
- Probes are in [SW-7716-probes/](SW-7716-probes/); the ones meant not to
  check are in `SW-7716-probes/reject/`.

## (a) Number patterns on a `Byte`

`a1-patterns.sw` checks, its 8 tests pass, and the five runners print the
same three lines. It has number patterns:

- in two `Byte` columns beside variables and an or-pattern (`| 1 | 2, 255`);
- through a synonym (`type Octet = Byte`);
- in record fields, with an or-pattern in a field (`flags = (128 | 129)`)
  and beside a `Nat` field with its own number pattern;
- in a constructor's argument, in a list inside it, and after a record
  pattern (`Data ({ kind = 9, .. }) [13, 10, ..rest]`);
- in `Option Byte`, in a list of pairs of bytes;
- in `matches | 9 | 10 | 13 | 32`, in a `match` lambda passed to `map`
  (the column's type is known only from the list).

Three `byComputing` theorems about them check, with the proof that the value
is small left a variable (`∀ (p q: 0 < 256): two { value = 0, small = p }
{ value = 0, small = q } = 0`).

**In proofs** (`a3-proofs.sw`): `width byte ≤ 8` by a match with number arms
beside `{ value = Succ (…), .. }` arms checks, and so does the lane's
`isBreakOfBreak`, whose left-out arms are the ones its hypothesis rules out.

**False statements** (`reject/a4-false-theorems.sw`), each refused, most
with a counterexample:

| Statement | Refused with |
|---|---|
| `width byte = 1`, arms `9` and `_` | `8` and `1` aren't equal; counterexample `byte = { value = 9, … }` |
| `width { value = 10, small } = 8` | computing the left side gives `0` |
| `width byte = 1` by `byComputing` alone | counterexample 9 |
| `byte.value ≠ 10`, arms `10` and `_` | expected type is `10 ≠ 10` |
| `byte.value = 10` given `(width byte == 0) = True`, arm `10` only | `E-NONEXHAUSTIVE`, counterexample `byte = { value = 13, … }` |

**Out of range** (`reject/a5-out-of-range-nested.sw`): `256` in a list, `300`
in an or-pattern and `1000` in a pair inside an option are each
`E-BYTE-LITERAL` at the number; `-1` is "these patterns match an `Int`, but
the argument has type `Byte`". `stitchwort explain E-BYTE-LITERAL` prints.

**Redundant arms** (`a6-redundant.sw`): exactly the arms that can't be
reached are reported (`10` twice; `10` after `{ value = 10, .. }`; an arm
after `_`; the second `13` of two or-patterns and a `13` after them), and no
other.

**The case tree with many arms** (`a2-arms.py N rest`): one `Case` on the
byte, then one `NumCase` on its value with an arm for each number: linear.

| Arms | Raw term (`dev term --raw`, bytes of text) | `check` |
|---|---|---|
| 16 | 13,763 | |
| 64 | 50,418 | |
| 128 | 99,466 | |
| 256 | 197,642 | 0.40 s |

With 256 arms and a `_` arm: checks; a test that every byte from 0 to 255
goes to its own arm passes; the runners print the same; with the arm for 7
written twice, that one is `W-REDUNDANT` and no other. Without the `_` arm:
finding 2.

The terms: in the lane's example `kindOf` (number patterns) and
`kindOfRecord` (`{ value = 10, small = _ }` patterns) give the same raw term
once spans are removed; `joined` (`crlf ++ crlf`) and `joinedCall`
(`Bytes.append crlf crlf`) differ only in `Loc` wrappers.

## (b) `a ++ b`

`b1-append.sw` checks, 7 tests pass, five runners print the same. The left
side is: a synonym of `Bytes` (on either side); a record's field; a call; a
section on each side (`(++ crlf)`, `(crlf ++)`); a fold's accumulator, whose
type is an unknown when the lambda is read (`foldLeft Bytes.empty (acc piece
=> acc ++ piece)`, and `foldRight`); a `let`-bound lambda with no types,
settled by its use on the next line. Three theorems check: `a ++ b =
Bytes.append a b`, `(a ++ b).toList = a.toList ++ b.toList` (both
`byComputing`), and a length law by `rewrite Bytes.lengthAppend`.

Refused (`reject/b2-append-refused.sw`), each `E-TYPE-MISMATCH`: a new type
around `Bytes` ("this is a `Wrapped`"), an abstract `t`, `Bytes ++ List
Byte`, `Bytes ++ Text`, `List Byte ++ Bytes` (each "expected … but this has
type …" at the right side), and an unknown never settled ("nothing here says
whether this joins texts, lists or `Bytes`").

A program's own types named `Byte` and `Bytes`
(`reject/e1-own-types-named-byte.sw.txt`) get neither: the number pattern is
"these patterns match a `Nat`, but the argument has type `Byte`", and `++` is
refused (finding 4 is about that message).

**No `Text` or `List` program changes**: `both-project/src/Probe/Join.sw`
(`++` on texts and lists, both sections, a fold, an untyped lambda, a text
pattern `"-" ++ rest`, `++` in a scrutinee, a `rewrite List.lengthAppend`
proof) and `Wire.sw` (`Bytes.append` by name, `Bytes.concat`, a theorem by
`Bytes.lengthAppend`): `stitchwort hash` prints the same 23 lines on the
baseline and on `sw-7716` (`diff` empty). So `Bytes.append` has the hash it
had in the library, and what calls it keeps its own.

## (c) `Bytes.append` in the core

**The native**: `c1-big-append.sw` joins pieces of 4,000,000 bytes 21 times.
`run` 0.53 s, `run --machine` 0.54 s, `run --native` 0.55 s on `sw-7716`;
the baseline with `Bytes.append` written by name, 0.54 s and 0.51 s. So `++`
runs the native, bound as before. `run --js` takes 12.66 s on both binaries
(the same, so not this change; noted in the findings worth filing).

**No import**: `c2-no-import.sw` never imports `Bytes` and joins two
(`Std.Bytes` in a type): checks and prints `4 True` on five runners.

**A cache written by the older compiler** (`both-project/`, one cache folder
for both binaries, each with its own std):

```
## 1 baseline sw-7923 into shared cache     checked 2 namespaces of both-project
## 2 sw-7716 on the same cache              checked 2 namespaces of both-project
## 3 sw-7716 test + run on it               2 test(s): 2 passed … [65, 13, 10, 104, …, 13, 10]
## 4 baseline again on the same cache       checked …  same output
## 5 sw-7716 check --carry-over             checked 2 namespaces of both-project
```

No crash, no stale entry used wrongly in either direction. (The entries are
keyed by the build, so each binary checked the project itself; that is the
point.)

**Backends**: `--js`, `--machine`, `--reference` and `--native` (without
`--optimize`) ran for every accepted probe and agreed. `--native --optimize`
and `build` (which link with a C compiler) weren't run.

## (d) Missing-case messages

`reject/d1-missing.sw`, on `sw-7716`:

| Match on | Message | Suggested arm |
|---|---|---|
| a `Byte` | "no arm matches numbers other than 0 and 1, such as 2" | `\| x => ?` (checks) |
| `Option Byte` | "… other than 0, such as 1, in the case `Some _`" | `\| Some value => ?` (checks) |
| `Option (Option Byte)` | `Some None`, `Some (Some _)` | `\| Some None => ?`, `\| Some (Some value) => ?` (check) |
| `List Byte` | `\| [Byte.%mk _ _] => ?`, `\| [Byte.%mk _ _, _, .._] => ?` | `\| [Byte.%mk value small] => ?` … (**doesn't parse**) |
| `Pair Byte Byte` | "in the case `(Byte.%mk _ _, _)`" | `\| (Byte.%mk value small, x) => ?` (**doesn't parse**) |
| a record with a `Byte` field | "in the case `Header.%mk _ _`" | `\| Header.%mk kind1 length1 => ?` (**doesn't parse**) |

Finding 1. `reject/d3-suggested-arm.sw.txt` pastes the suggested arms in:
`[E-PARSE] expected a pattern, but found `.``.

## Findings

### 1. Must-fix before merge: `Byte.%mk` in missing-case messages, with a suggested arm that doesn't parse

```
def inList: List Byte → Nat
  | [] => 0
  | [10, .._] => 1
  | [_, 13, .._] => 2
```

```
[E-NONEXHAUSTIVE] Error: missing cases: no arm matches 2 patterns
| [Byte.%mk _ _] => ?
| [Byte.%mk _ _, _, .._] => ?
try: add `| [Byte.%mk value small] => ?`, `| [Byte.%mk value small, x, ..xs] => ?`
```

and for `Pair Byte Byte` with arms `(0, _)` and `(_, 0)`: "in the case
`(Byte.%mk _ _, _)`", `try: add | (Byte.%mk value small, x) => ?`.

The branch's change to `missing.rs` hides the byte's record in two cases:
where the byte's value is the column with the gap (`hide_gap`), and where
its value is a known number. A byte that was split by an earlier arm and is
*not* where the gap is (the first element of the list above; the first of
the pair) is still printed as its constructor. A `Byte` shape whose value
isn't a known number should print as `_` (and be named as a variable in the
suggestion), as a `Char` does: the same probes with `'a'` patterns say `[_]`,
`[_, _, .._]`, `(_, _)` and suggest `| [x] => ?`, `| (x, y) => ?`
(`reject/d2-baseline-analogues.sw`).

How new it is: the baseline prints the same internal name for the same
matches written with `{ value = 10, .. }` patterns (d2 on `sw-7923`; it is
slightly worse there, `Byte.%mk _ _` twice), so the mechanism is older. But
only this branch makes a byte pattern something a newcomer writes, in a
list, without ever seeing the record.

### 2. Follow-up: 256 arms, one for each byte, aren't exhaustive, and the example value isn't a byte

`a2-arms.py 256 norest`:

```
[E-NONEXHAUSTIVE] Error: missing case: no alternative of this `match` matches numbers
other than 0, 1, 2, 3, 4, …, such as 256
try: add `| x => ?`
```

The value column is a `Nat`, so the check doesn't know it is under 256.
Either accept the match (the `small` field refutes the rest), or keep
refusing it and say why; in both, never offer a number above 255 as the
example. The same for "such as 300" whenever the numbers named reach 255.

### 3. Follow-up (older than the branch): a record pattern's missing case names `T.%mk` and suggests an arm that doesn't parse

`reject/d1-missing.sw` `inRecord` and `reject/d2-baseline-analogues.sw` on
both binaries: "in the case `Header.%mk _ _`", `try: add | Header.%mk kind1
length1 => ?`. Any record with a number pattern in a field; nothing to do
with bytes, but found here. It should be `{ kind, length }` or `_`.

### 4. Follow-up: `++` refused on a program's own type named `Bytes` says "this is a `Bytes`"

`reject/e1-own-types-named-byte.sw.txt`:

```
[E-TYPE-MISMATCH] Error: `++` joins two texts, two lists or two `Bytes`
 15 │ def join (a b: Bytes): Bytes := a ++ b
    │                                 ───┬──
    │                                    ╰──── this is a `Bytes`
```

Right to refuse, but the message contradicts itself. Naming the library's
type in full when the names clash (`Std.Bytes`) would do.

### 5. For the record: the branch's history

The commit that holds the whole change is titled "WIP, unfinished and
unverified: the lane's tree as it stood when the agent stopped at 01:14";
the last commit says it was verified after merging main with no file
changes. I found nothing unfinished in the code or the docs it touches, but
whoever merges should know the lane didn't end with its own report of what
was left.

### Worth filing separately

- `run --js` takes 12.66 s for `c1-big-append.sw` against 0.5 s on the
  machine, on both binaries: `Bytes` joins (or `Text.repeat` and `.utf8`) of
  megabytes are slow in the JavaScript backend. Not traced.
- A `match byte, h with | 10, _ => …` where `h: byte.value = 10` is
  `E-NONEXHAUSTIVE`; the hypothesis isn't used to close the rest, though
  `(width byte == 0) = True` is in the lane's own example. Expected, perhaps;
  noted in case it isn't.

## Not checked

- Plain main as the baseline; SW-7923's binary stood in.
- `--native --optimize` and `stitchwort build` (they need a C compiler).
- The natives' pin table itself (`crates/core/src/pins.rs`) by reading; only
  that the hash of a caller of `Bytes.append` is unchanged and that the
  native runs.
- The guide's and `docs/syntax.md`'s new text, the lane's snapshots and
  tests, and any test suite.
- The language server (hover on `++`, the quick fix for the suggested arm),
  `fmt` on the new forms beyond formatting these probes, and the self-hosted
  formatter (no new syntax: both forms parsed before).
- The check cache across an upgrade for the *library's* entries
  (`share/stitchwort/std.cache`), and a project whose cached entries name
  `Bytes.append` under a parallel check with more than two workers.
- A number pattern on a `Byte` where the column's type is still an unknown
  when the match is compiled, beyond the `map (match | 0 => …)` case, which
  worked.
