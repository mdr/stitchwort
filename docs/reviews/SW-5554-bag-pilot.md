# SW-5554: abstract `Bag`, the friction pilot

Opus lane, 2 December 2026. Stage 2 of docs/proposals/abstract-types.md: `Bag` is
`abstract`, so outside `Std.Bag` its fields can't be read and its functions compute on
values only (D3868). Matt asked for the pilot to measure "how much friction this adds"
(D3868, D3869); this is that measurement. Counts are **[measured]** unless marked.

## Summary

Little friction for Bag. Std needed one new function (`Bag.toMap`, which the note
planned) and 8 short lemmas. No std proof outside `Bag.sw` changed, and inside it no
proof got longer. Outside std, every break was a field read (`.counts`, `.positive`),
fixed by the same word swapped (`.toMap`, `.toMapPositive`), plus one lemma step in 5
proofs. No AoC proof stopped computing because a variable bag no longer unfolds. The
two real costs are both in stage 1's machinery, not in the approach: an equation
*between bags* can't be proved by computing even when it is closed (F1), and a `def` in
the home doesn't see earlier sealed functions (F2).

## What changed in std

- `abstract type Bag`.
- **New function:** `Bag.toMap` (the map of counts, §5.4 item 6), 6 lines with its doc.
- **New lemmas (8, 51 lines with docs and blank lines):** `toMapPositive`,
  `getOrToMap`, `getToMap` (the note's `bag.toMap.get x = Some n ↔ 0 < n ∧ bag.count x
  = n`), `getToMapNone`, `toListToMap`, `toBagNil`, `toBagCons`, `singletonAdd`. All are
  stated with Bag's functions only. Five are about `toMap`. The other three are the
  ones §6a named as missing. Proofs: four `byComputing` one-liners; `getToMap` and
  `getToMapNone` take 10 lines each; `toBagCons` takes 6 (ext plus four rewrites).
- **Statements restated, proofs unchanged (8):** `sameCounts`, `countSome`, `getSame`,
  `occurrencesToList`, `weightAddCount`, `weightFoldAdd`, `sumByCounts` and
  `memCountsValuesFromList` mentioned `.counts` in their statements. They now say
  `toMap` or `entries`. Inside the home these unfold to the field, so not one proof
  line changed. Now no theorem's statement in `Bag.sw` mentions a field; only `def`
  bodies do.
- **`Bag.instOrd`** keyed on `bag.toMap`, not `bag.counts`. The brief asked me to
  confirm that it could stay: it *could*, since it is in the home and checks. But
  instances aren't sealed, so outside callers would compare bags by unfolding them into
  maps. Through the sealed `toMap` it computes on values only, like everything else.
  This was a one-token change.
- **`Bag.decEq`**: two lines changed (`a.counts` to `a.toMap`), same length, forced by
  F2.
- Std proofs outside `Bag.sw` that changed: **none**. Nothing else in std uses Bag (one
  doc comment in `List/Sort.sw` showed `.toBag.counts`; it now shows `.entries`).

## Proofs that got harder

| Where | Before | After | Why |
| --- | --- | --- | --- |
| `examples/accept/bag.sw` `drained` | `["tea"].toBag.take "tea" = Bag.empty := byComputing` | `rewrite Bag.toBagCons "tea" [], Bag.toBagNil then Bag.takeAdd Bag.empty "tea"` | F1: closed, but its type is `Bag` |
| `Aoc.Common.Proofs.countsActive` | one `calc` step | two steps (`Bag.getOrToMap` first) | `map.getOr x 0` no longer unfolds to `count` |
| 2021 day 5 `containsTwice` | `:= Bag.countFromList listed p` | `rewrite Bag.getOrToMap … then Bag.countFromList …` | same |
| 2024 day 11 `representsCounts` | one rewrite | plus `Bag.toListToMap` | `toMap.toList` no longer unfolds to `entries` |
| 2018 day 4 `minuteScores`, `pairScores` (measured on a scratch copy before the AoC session moved the day) | `rewrite missing at counted` | `rewrite (Bag.getToMapNone …).forward missing at counted` | `count` no longer unfolds to `Map.get` |

Each of these got one step or one line longer. None became impossible. Every stuck goal
printed as written, with the `E-REFL`/`E-TYPE-MISMATCH` note naming the stuck
functions and listing lemmas. The lemma needed was always in that list, though in long
lists (15 names) it wasn't first.

**Silent breaks** (a proof that leaned on Bag unfolding without naming a field): **0**.
Rechecked with `--no-project-cache`: 2020 day 10, 2024 day 1, 2025 day 8, 2026 day 1, and
the examples `bag-membership`, `lint-membership`, `docs/guide/examples/library.sw` and
`web/guide/14-map-set.sw`. These use only `count`, `toBag`, `entries`, `containsReads`
and `mostCommon`, all through lemmas or closed computations.

## AoC and the other callers

Before this lane, at `c1fa3b106`, the checks found:

| Namespace | Line | What it reached for | Replacement | Work |
| --- | --- | --- | --- | --- |
| `Aoc.Common` (`Life.sw:14`) | `.toBag \|> .counts` (a `Map c Nat` for the step) | `.toMap` | 1 token, plus 1 `calc` step in `Proofs/Life.sw` (`Bag.getOrToMap`). Breaks 2018 days 3 and 6 by cascade |
| 2018 day 2 (`Day02.sw:31`) | `.counts \|> .values` | `.toMap \|> .values` (`memCountsValuesFromList` now states `toMap`) | moved by the AoC session (`b23649b63`) onto Bag's own functions |
| 2018 day 4 (`Day04.sw:141,151`; `Part1.sw`, `Part2.sw`) | `.counts` with `Map.maxKeysBy`; `.toBag.positive`; `Bag.countSome` on the map | `toMap`, `toMapPositive`, `getToMapNone` (on a scratch copy: 8 lines, 2 rewrites) | moved by the AoC session (`b23649b63`) |
| 2021 day 5 (`Day05.sw:60`, `Proofs.sw:57-74`) | `.counts \|> .count`, `Map.filter`, `Map.sizeFilter` on the counts | `.toMap` | 9 tokens, plus 1 rewrite (`Bag.getOrToMap`) |
| 2024 day 11 (`Day11.sw:45`, `Counting.sw:72-107`, `Tests/Examples.sw:45`) | `.counts` as the blink state; `Bag.sumByCounts` | `.toMap` | 6 tokens, plus 1 rewrite (`Bag.toListToMap`) |

On the coordinator's word, this lane moved Common, 2021 day 5 and 2024 day 11. The
coordinator listed only the first two; 2024 day 11 is not an AoC-session day either,
and it would have broken `main`. Each touched namespace checks, and the tests of 2021
day 5, 2024 day 11 and 2018 day 6 pass. `games/` and `tools/` don't use Bag.
`examples/accept/map-set.sw:101` and `web/guide/14-map-set.sw:6` read `.counts`; they now
use `.entries` and `.toMap`.

**Estimate for this kind of move:** about 5 minutes a day: swap `.counts` for `.toMap`,
run the check, then add the one lemma step its note names.

## Findings

**F1 (high for Set and Map, medium for Bag): a closed equation whose type is the
abstract type is refused.** Rule 3 now accepts only sides whose normal form is
first-order (`first_order`, `abstract_types.rs`, the fix for review F1). A `Bag`'s
normal form holds its proof field, a lambda, and `Map`'s quotient, so
`["tea"].toBag.take "tea" = Bag.empty := byComputing` fails, though it is closed. The
note lists `Bag Nat` as a type rule 3 should cover. Equations whose type is `Nat`,
`Bool` or `List` *over* bags work (`.count`, `==`, `.entries`). Workarounds: state it
with `==` (`(… == Bag.empty) = True`), or prove it with lemmas as `drained` now does. A
fix would be for `first_order` (and the comparison) to skip erased proof fields, and
treat a quotient's `Quot.mk` as a constructor. Whether that reopens the review's F1
hole needs an Opus look: a proof field's lambda is never eliminated into data, so I
think it doesn't [inferred]. Set and Map have the same shape, so stage 3 would meet
this at once (only one such closed theorem in the repo today, in
`examples/accept/quot-protomap.sw`, on a type of its own).

**F2 (medium, a stage 1 bug): inside the home, a `def`'s body doesn't unfold the
home's earlier sealed functions; a `theorem` does.** Probe (a program project, scratch):

```
namespace Probe.Seal
abstract type T = { n: Nat }
def T.get (t: T): Nat := t.n
theorem T.inTheorem ∀ (a b: T) (h: a.n = b.n): a.get = b.get := h   -- checks
def T.inDef (a b: T) (h: a.n = b.n): a.get = b.get := h             -- E-TYPE-MISMATCH
```

§6a rule 1 says each `def` gets the earlier functions in its `unfolding` list. Here
`Bag.decEq` hit it: it had to be rewritten to go through `toMap` everywhere. Worth a
ticket, with `T.inDef` as the accept example.

**F3 (low): the E-ABSTRACT function list shows internals.** "a `Bag` is made, read and
changed with its functions: `Bag.Positive`, …, `Bag.example`, …, `Bag.lessOne`". These
are helpers, and an example value. That needs `@[internal]` (SW-2037), as the note's
leak report does.

**F4 (low): lemma lists in the notes are long and unordered.** "lemmas about
`Bag.toMap`, `Bag.fromList` and `Bag.count`" listed 12 names with the one wanted
(`getOrToMap`) fourth. Ranking the lemmas whose statement mentions *all* the stuck
functions first would have put it first [inferred].

## Leak reports: `T.ext` and nested induction (brief item 3)

- **Bag:** nothing to do. Std records get no generated `T.ext`
  (`derive_ext.rs`: none for library files), and Bag's proof field isn't an equation in
  any case. `Bag.ext` is the hand-written one, stated with `count`. That is API, not a
  leak. No type can practically nest through `Bag`: its parameter needs an `Ord`
  instance, which a type being declared doesn't have yet.
- **Program abstract types: the note leaves both cases open,** so I implemented
  nothing. Probes:
  - With `abstract type Pt = { px: Nat, py: Nat }` in `Probe.Home`, `Pt.ext a b h`
    from outside checks and wants `h: a.px = b.px`, a goal no caller can write.
  - With `abstract type Box a = | One … | Two …` in the home and `type Crate = | Empty
    | Packed (box: Box Crate)` outside, `Crate.induct` is generated. Its `Packed` case
    needs `Crate.%Probe.Home.Box%All motive box`, a predicate over `Box`'s
    constructors, which the caller can neither name (`Box.All` is `E-UNKNOWN-NAME`) nor
    prove. So induction on a type nested through an abstract one can't be used outside
    the home. That matters for stage 3: `type Dir = | Dir (entries: Map Text Dir)` would
    lose its induction once Map is abstract [inferred from the Box probe].

**Decision for Matt:** generated `T.ext` of an abstract type: home-only, like
`f.unfold`? [rec: yes. Its statement names fields, which §6a's completeness rule item 5
says the API must never do. The home writes its own `T.ext` in terms of its functions,
as `Bag.ext` does.] Nested induction through an abstract type: [rec: no change until
Map's stage; then the home exports an `All`-style lemma per container, decided with
stage 3, since `Map` is the only container anyone nests through.]

## Is compute-on-values workable for Set and Map?

Yes, with F1 fixed first, as far as this pilot can tell [inferred from Bag]:

- **Set** is Bag's shape: one field (`items: Map k Unit`), and 14 AoC lines borrow Map
  lemmas through it (`keysDistinct`, `memKeys`, `sizeInsert`). Each is a missing Set
  lemma, all in proofs, no programs, so there is less to move than Bag had. The proofs
  should stay one step longer at most, as here.
- **Map** is harder. Its functions are written over a quotient, so on variables they
  were already stuck in `Quot.lift` (§2.3); sealing them loses little. But closed
  equations *at* Map are where F1 bites. Nesting through `Map` (`Map Text Dir`) loses
  induction (above). The five quotient examples move or keep a copy (§5.5).
- The completeness checklist held. The lemmas Bag lacked were exactly the "case
  equations" (`toBagNil`, `toBagCons`), the "defining equations" (`singletonAdd`), and
  the conversion's reader lemmas (`getToMap`, `getOrToMap`, `toListToMap`). Nothing
  outside those kinds was needed.

## Tests run

All in the worktree, one at a time, with `STITCHWORT_JOBS=2` and `nice`:

- `check --std` `Bag/Bag.sw`, `List/Sort.sw`; `test --std` `Bag/Bag.sw` (13 passed).
- `check` `examples/accept/{bag,bag-membership,lint-membership,map-set}.sw`,
  `docs/guide/examples/library.sw`, `web/guide/14-map-set.sw`.
- `check` of 2018 days 2, 3, 4 and 6, 2020 day 10, 2021 day 5, 2024 days 1 and 11, 2025
  day 8 and 2026 day 1. Four were run with `--no-project-cache`. `test` of 2021 day 5,
  2024 day 11 and 2018 day 6.
- `hash_stability::prelude`, re-recorded: only `Std.Bag.*` lines and `Std.List.toBag`
  moved. Sealed definitions gain `.%body` and `.unfold` entries.
- `task audit:touched -- Std.Bag`: 60 theorems and 19 generated lemmas, 0 failed.
- `std_library::the_library_has_no_unreachable_arms`: passed.
- `task test:example NAME=abstract-type,bag,map-set`: 7 tests passed.
