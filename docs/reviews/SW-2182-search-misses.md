# SW-2182: how well `stitchwort search` finds std lemmas that AoC code once restated

Measured the 32 named AoC lemmas in §A of
[SW-2159-aoc-lemmas-to-std.md](SW-2159-aoc-lemmas-to-std.md) that had a named
std (or `Aoc.Common`) equivalent; the four tactic/rewrite rows (`memOfEq`,
`memEq`, `getOrSome`, `flatMapSome`) and the day-12 `total` block were left
out. Statements were taken from git before their deletion in SW-2167
(`fb674f8ded^`, `f350796817^`, `5da8f6a89a^`). Every lemma was probed twice:

- **Mode 1 (`search`)**: its statement shape written as a type pattern in the
  guide's form (named holes ascribed at first use, premises as arrows). Five
  queries naming AoC-local types or definitions (`sizeWithin`,
  `containsInsertEither`, `containsInsertAll`, `positionExt`, `positionEta`)
  were given a tiny scope file defining the same local types/definitions, with
  no theorem in it, so no open copy was searched. For six queries with more
  than 200 matches, a `--limit 2000` rerun confirmed whether the target was
  present anywhere.
- **Mode 2 (`search --at`)**: a probe file with the exact original theorem
  statement as `theorem probe … := ?`, searched with `--at FILE:LINE --json`.
  "Found" means the target lemma appears anywhere in `--at`'s output, in its
  closing/applicable results or its rewrites. Two targets
  (`nearSelf`, `containsInsertAll`) appear only as rewrite suggestions; the
  other 13 are closing/applicable results.

**Counts** (32 lemmas): mode 1 found the target for **10** and missed **22**;
mode 2 found it for **15** and missed **17** (13 closing/applicable, 2
rewrites only). Every mode-1 hit is rank 1 (two only through the relaxed pass:
`sizeWithin`, `containsInsertEither`); every mode-2 hit is rank 1 except
`natEqSelf`, which is rank 2 behind `DecEq.refl`. `boolOfIff` is counted as
found via the exact current std lemma `Bool.eqOfIff` (rank 1 in both modes);
§A's listed name `Bool.eqOf` itself was not found in either mode. Judged
strictly against §A's listed names the counts would be 9/32 and 14/32.
`nextIs` is measured against the current std `Int.toNatCheckedSome` (the §A
note's "after N1" lemma), which is found rank 1 in both modes; §A's other
`Aoc.Common` targets (`positionExt`, `positionEta`) are not in std.

| AoC lemma | Std lemma it restated | Query (type pattern) | Mode 1 `search` | Mode 2 `search --at` | Cause if missed |
| --- | --- | --- | --- | --- | --- |
| `leBoth` | `Nat.leAntisym` | `(?a: Nat) ≤ ?b → ?b ≤ ?a → ?a = ?b` | #1 of 7 | closing #1 (`withHypotheses`) | — |
| `natEqSelf` | `Nat.equalRefl` | `((?n: Nat) == ?n) = True` | missed (39 results) | closing #2 (`exact`; #1 `DecEq.refl`) | mode 1: `==` elaborates via the `DecEq` interface (`(.decEq _).holds`), std states primitive `Nat.equal` |
| `natSound` | `Nat.equalSound` | `((?m: Nat) == ?n) = True → ?m = ?n` | missed (2 results) | closing #1 (`withHypotheses`) | mode 1: same `==`/`DecEq` vs `Nat.equal` mismatch |
| `natEqAbove` | `Nat.equalOfLess` | `?n < (?m: Nat) → ((?m) == ?n) = False` | #1 of 7 (relaxed) | closing #1 (`withHypotheses`) | — |
| `boolEqSelf` | `DecEq.refl` | `((?b: Bool) == ?b) = True` | #1 of 23 | closing #1 (`exact`) | — |
| `eqTrue` | `DecEq.refl` | `(?x: Nat) = ?y → ((?x) == ?y) = True` | missed (1 result) | missed (closes via `Nat.equalReads` #1) | equality premise `x = y` must be rewritten first; `DecEq.refl` only has the reflexive `x == x` shape |
| `equalOf` | `DecEq.refl` | `(?a: Nat) = ?b → ((?a) == ?b) = True` | missed (1 result) | missed (closes via `Nat.equalReads` #1) | same equality-premise/reflexivity mismatch |
| `boolOfIff` | `Bool.eqOf` (now exact `Bool.eqOfIff`) | `((?one: Bool) = True ↔ ?other = True) → ?one = ?other` | listed `Bool.eqOf` missed; `Bool.eqOfIff` #1 of 14 | listed `Bool.eqOf` missed; `Bool.eqOfIff` closing #1 (`withHypotheses`) | `Bool.eqOf` takes two direction arguments; `Bool.eqOfIff` matches the Iff premise exactly |
| `blockLengthLeProduct` | `Nat.leMulPos` | `1 ≤ (?copies: Nat) → (?blockLength: Nat) ≤ ?blockLength * ?copies` | #1 of 36 | closing #1 (`withHypotheses`) | — |
| `copiesLeProduct` | `Nat.leMulPos` | `1 ≤ (?blockLength: Nat) → (?copies: Nat) ≤ ?blockLength * ?copies` | missed (31 results) | missed (suggests `Nat.mulComm` rewrite, not target) | argument order / commutativity: target says `x ≤ x * y`, this says `y ≤ x * y` |
| `maxAtLeast` | `Nat.leMaxLeft`, `Nat.leMaxRight` | `(?m: Nat) → (?n: Nat) → (?m ≤ Nat.max ?m ?n ∧ ?n ≤ Nat.max ?m ?n)` | missed (0 results) | missed (closes via `Bool.andElim`, `And.Both`, …) | conclusion is a conjunction; std splits it into two lemmas, and search does not split the pattern's conjunction |
| `digitCountNonZero` | `Nat.digitCountPos` | `Nat.digitCount (?x: Nat) ≠ 0` | missed (658 results) | missed (3 applicable, none target) | `x ≠ 0` vs `0 < x`: equivalent but different heads, bridged by `Nat.nonzeroOfPos` |
| `digitListNonZero` | `Nat.digitsNonEmpty` (`Nat.digitCountLength`) | `((?x: Nat).digits).toList.length ≠ 0` | missed (659 results) | missed (3 closing, none target) | length `≠ 0` vs `1 ≤ Nat.digitCount`; needs `Nat.digitCountLength`/unfolding |
| `nearSelf` | `Nat.absDiffSelf` | `((?r: Nat).absDiff ?r ≤ 1) = True` | missed (565 results) | rewrite #1 (closes `byComputing`) | mode 1: Bool proposition `(… ≤ 1) = True` vs equation `Nat.absDiff m m = 0` |
| `absDiffFixed` | `Nat.absDiffSelf` | `(?a: Nat) = ?b → ?a.absDiff ?b = 0` | missed (0 results) | missed (rewrites `h`, not target) | premise `a = b` must be rewritten; target only has equal arguments `m` and `m` |
| `foldMinLe` | `List.foldMinLeStart` | `(?xs: List Nat).foldLeft ?start Nat.min ≤ ?start` | missed (704 results) | missed (suggests `List.foldLeftOrdMinNat`, not target) | concrete `Nat.min`/`Nat.le` vs generic `Ord.min`/`Ord.le` typeclass statement |
| `foldMinLeMember` | `List.foldMinLeMember` | `?x ∈ (?xs: List Nat) → (?xs.foldLeft (?start: Nat) Nat.min) ≤ ?x` | missed (25 results) | missed (12 applicable, none target) | same `Nat.min` vs `Ord.min` typeclass mismatch |
| `findMapAny` | `List.memOfFindMap` | `(f: a → Option b) → (found: b) → (xs: List a) → xs.findMap f = Some found → List.Any (x => f x = Some found) xs` | missed (0 results) | missed (2 applicable: `memFilterMapElim`, `memMapAny`) | `List.Any (x => …)` vs `∃ (x ∈ xs) => …`; also parameter order differs |
| `filterMapNotNil` | `List.memFilterMapIntro` | `(f: a → Option b) → (x: a) → (y: b) → f x = Some y → (xs: List a) → x ∈ xs → xs.filterMap f ≠ []` | missed (0 results) | missed (6 applicable, none target) | conclusion is nonemptiness `≠ []`; target concludes membership `y ∈ filterMap`, which implies it |
| `zipNext` | `List.zipWithNextZip` | `List.zip [(?x: Nat), ..?xs] ?xs = List.zipWithNext [(?x), ..?xs]` | missed (224 results) | closing #1 (`exact`) | mode 1: equation orientation is reversed and the other side is `List.tailOf` in std |
| `memSort` | `List.memPerm` (with `List.sortPerm`) | `(?id: Nat) ∈ (?ids: List Nat).sort ↔ ?id ∈ ?ids` | missed (45 results) | missed (only `Iff.symm` applicable) | target is a composition: `sortPerm` gives the `Perm` proof, `memPerm` transports membership; no single `List.memSort` theorem |
| `sizeWithin` | `Set.sizeSubset` | `Within (?small: Set Computer) ?big → ?small.size ≤ ?big.size` | #1 of 1 (relaxed) | closing #1 (`withHypotheses`) | — |
| `containsInsertEither` | `Set.containsInsertElim` | `((?seen: Set Guard).insert ?key).contains ?guard = True → (?guard = ?key) ∨ (?seen.contains ?guard = True)` | #1 of 2 (relaxed) | closing #1 (`withHypotheses`) | — |
| `containsFromList` | `Set.containsFromListIff` | `(Set.fromList (?letters: List Char)).contains ?question = ?letters.contains ?question` | missed (223 results) | missed (suggests `Set.containsFromList` rewrite, not target) | Bool equality vs `Iff` of memberships; target also needs the `List.memContains` bridge |
| `containsInsertAll` | `Set.containsFoldInsert` | `((?plots: List Position).foldLeft ?seen Set.insert).contains ?position = True ↔ ((?seen.contains ?position = True) ∨ (?position ∈ ?plots))` | missed (45 results) | rewrite #1 (leaves goal open) | `Iff` with list membership `position ∈ plots` vs equation with `List.any … sameKey`; needs a `List.memContains`/`anyCong` wrapper |
| `orFalse` | `Bool.orFalse` | `(?p: Bool) = False → (?p ∨ ?b) = ?b` | missed (21 results) | missed (closes via hypothesis `h`; suggests `Bool.orComm` rewrite, not target) | target is the right-sided-False special case `(b ∨ False) = b`; this has a `p = False` premise and arbitrary `b`, and is closed by rewriting `h` |
| `andTrueLeft` | `Bool.andFalseElim` | `(?a: Bool) = True → (?a ∧ ?b) = False → ?b = False` | missed (13 results) | missed (5 closing, none target) | target concludes a disjunction `a = False ∨ b = False`; the extra `a = True` hypothesis selects the right side, needing an `Or` elimination |
| `memAppendLeft` | `List.memAppendLeft` | `(?x: _) ∈ (?xs: List _) → ?x ∈ ?xs ++ ?ys` | #1 of 19 | closing #1 (`withHypotheses`) | — |
| `memAppendRight` | `List.memAppendRight` | `(?x: _) ∈ ?ys → ?x ∈ ?xs ++ ?ys` | #1 of 19 | closing #1 (`withHypotheses`) | — |
| `positionExt` | `Aoc.Common.Proofs.positionExt` | `(?position: Position).row = ?other.row → ?position.column = ?other.column → ?position = ?other` | missed (only local `Main.Position.ext` #1) | missed (closes via local `Main.Position.ext` #1, not target) | target is in the AoC project namespace, not std / not loaded in library-only search |
| `positionEta` | `Aoc.Common.Proofs.positionExt` | `({ row = (?position: Position).row, column = ?position.column }: Position) = ?position` | missed (only local `Main.Position.ext` #1) | missed (0 results) | target is not in the loaded namespaces, and the eta statement differs from `positionExt`'s field-extensionality shape |
| `nextIs` | `Int.toNatCheckedSome` | `(?next: Int).toNatChecked = Some ?position → ?next = ?position.toInt` | #1 of 1 | closing #1 (`withHypotheses`; also `afterObligations` and rewrite) | — |

## Misses grouped by cause

Counts below are lemmas, with mode-1 / mode-2 miss counts in parentheses.
Several lemmas miss in both modes for the same reason.

### 1. Different but equivalent conclusion shape (9 lemmas; mode 1: 9, mode 2: 7)

The statement is a corollary or re-encoding of the std lemma, not the same
proposition, so search does not match it without a bridge lemma, unfolding or
rewrite.

- `digitCountNonZero`: `x ≠ 0` vs `0 < x` (`Nat.nonzeroOfPos`).
- `digitListNonZero`: `(digits x).toList.length ≠ 0` vs `1 ≤ digitCount x`
  (`Nat.digitCountLength`).
- `nearSelf`: Bool assertion `(r.absDiff r ≤ 1) = True` vs equation
  `Nat.absDiff m m = 0`; mode 2 finds the target as rewrite #1 (closing by
  `byComputing`).
- `findMapAny`: `List.Any (x => f x = Some found) xs` vs
  `∃ (x ∈ xs) => f x = Some y` (plus different parameter order).
- `filterMapNotNil`: nonemptiness `xs.filterMap f ≠ []` vs membership
  `y ∈ List.filterMap xs f`.
- `containsFromList`: Bool equality of `contains` vs `Iff` of set/list
  memberships; needs the `List.memContains` bridge.
- `containsInsertAll`: `Iff` using `position ∈ plots` vs equation using
  `List.any … sameKey`; mode 2 finds the target as rewrite #1, leaving the goal
  open.
- `orFalse`: premise `p = False` and arbitrary `(p ∨ b) = b` vs the right-sided
  `(b ∨ False) = b`; rewriting the hypothesis closes it.
- `andTrueLeft`: target gives `a = False ∨ b = False`; the `a = True` hypothesis
  selects the right disjunct, needing `Or` elimination.

### 2. Equality premise must be rewritten first (3 lemmas; mode 1: 3, mode 2: 3)

The goal's equation hypothesis specialises or moves the lemma's arguments;
search matches the lemma as stated, not modulo hypothesis rewriting.

- `eqTrue` and `equalOf`: `x = y → (x == y) = True` vs `DecEq.refl`'s
  no-premise `(x == x) = True`. Mode 2 closes with `Nat.equalReads` #1, not
  `DecEq.refl`.
- `absDiffFixed`: `a = b → a.absDiff b = 0` vs `Nat.absDiffSelf`'s
  `Nat.absDiff m m = 0`; rewrite with `h` first.

### 3. Concrete `Nat` spelling vs generic `Ord` typeclass (2 lemmas; mode 1: 2, mode 2: 2)

- `foldMinLe` and `foldMinLeMember`: statements use `Nat.min`/`Nat.le`, std's
  `List.foldMinLeStart`/`List.foldMinLeMember` are generic over
  `[auto ord: Ord a]` and use `Ord.min`/`Ord.le`. Mode 2 suggests the bridge
  rewrite `List.foldLeftOrdMinNat`, not the target.

### 4. Target split or composed across several std lemmas (2 lemmas; mode 1: 2, mode 2: 2)

- `maxAtLeast`: conclusion is a conjunction; std provides `Nat.leMaxLeft` and
  `Nat.leMaxRight` separately, and search does not split the pattern's
  conjunction into conjunct queries.
- `memSort`: no single `List.memSort`; it is `List.sortPerm` plus
  `List.memPerm` applied to each direction.

### 5. Lemma in the project namespace, not in std / loaded namespaces (2 lemmas; mode 1: 2, mode 2: 2)

- `positionExt` and `positionEta`: the mapped target is
  `Aoc.Common.Proofs.positionExt`, not a std lemma. Library-only search and a
  standalone probe file do not load AoC namespaces; search found only the
  local record's generated `Main.Position.ext` where one existed. `positionEta`
  is also record eta, not `positionExt`'s statement.

### 6. Equation orientation and commutativity (2 lemmas; mode 1: 2, mode 2: 1)

- `copiesLeProduct`: `Nat.leMulPos` states `x ≤ x * y`; this lemma has
  `y ≤ x * y` and needs `Nat.mulComm`/argument swapping. Mode 2 suggests
  `Nat.mulComm` as a rewrite.
- `zipNext`: std's `List.zipWithNextZip` is stated with `zipWithNext` on the
  left and `zip xs (tailOf xs)` on the right; the AoC statement is the reverse
  orientation with `xs` already the tail. Mode 1 misses it; mode 2's exact
  closer finds it rank 1.

### 7. `==` operator elaborates through `DecEq` rather than `Nat.equal` (2 lemmas; mode 1: 2, mode 2: 0)

- `natEqSelf` and `natSound`: the pattern's `n == n` elaborated to
  `(DecEq.decide n n).holds` (interface projection), while
  `Nat.equalRefl`/`Nat.equalSound` state the primitive `Nat.equal n n = True`.
  Search does not unfold the instance projection to match them. Mode 2's goal
  terms do reduce and both targets are listed as closers.
