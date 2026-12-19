# SW-7322 review: derived induct in step form

Reviewed 19 Dec 2026 (Fable, paper lane): branch `lane/SW-7322`, commit
`e7ffc3ac3a`, against main's release binary (built from `e81cfa0bec`, which
still prints the old body, `case x of …`).

## Verdict: merge

No counterexample found, nothing narrowed, no statement changed. Two small
follow-ups, neither blocking:

1. `docs/proposals/nested-data-types.md` line 938-939 still says the
   container helpers are "defined in one group with `T.induct`". The group
   is now `T.%step%induct` and the helpers; `T.induct` is defined after it.
   One sentence to correct.
2. The three new names have no display form in `def_display`
   (`crates/core/src/pretty.rs:332`), so a printed term that mentions them
   shows `Ranked.%hyp%induct motive x`, where `%m1%induct` shows as "(helper
   1 of Ranked.induct)". I found no way for a user to reach such a term
   (below), so this only affects `dev term` today. Worth a line each
   ("(hypotheses of T.induct)", …) the next time that function is touched.

## 1. `T.induct`'s statement is unchanged

Three independent pieces of evidence.

**The code that builds the type is untouched.** The diff changes nothing
between the start of `define_inducts` and the `declare_def` of `induct`
except adding the `define_induct_hyp` call before it; `cases_pi`,
`case_type`, `motive_type`, `self_type`, `wrap_indices_pi` and
`wrap_params_pi` are not in the diff.

**Interface hashes.** `T.induct` is declared a theorem (`declare_def(…,
true, false, …)`, before and after). A reference to a theorem is hashed by
its interface hash, which covers the statement's kernel term alone
(`crates/core/src/hash.rs`, module doc and `interface_hash_in`). So any
declaration that refers to `T.induct` keeps its hash exactly when the
statement is the same term. In the 17 re-recorded snapshots the only lines
that moved are `T.induct`, `T.%m{k}%induct` and the three new names (I
filtered the commit's snapshot diff for changed lines not ending in
`induct <hash>`: none). Unmoved, and referring to `T.induct`: every
`T.inductMem` (`Packet`, `Rose`, `Ranked` (indexed), `Node` in
`nested-data-induction`, and the rest), and the user theorems `numbersLe`,
`rankedPositive`, `nestInduct`, `sparseInduct`, `crateInduct`.
`hash_stability::examples` and `::projects` pass in the worktree with
`STITCHWORT_TIER=all` for all 17 plus `indexed-families`.

**Kernel types printed by both binaries.** `stitchwort --full-goals dev
term --type FILE NAME…` prints a declaration's kernel type with nothing
cut. For every `T.induct` and `T.inductMem` in the 17 examples (57 names)
and in two probe files of my own (21 more), the `type:` lines from main's
binary and the lane's are byte-identical (`cmp`); no line contains `…`.
For seven of them I also compared `--raw` (the kernel tree in Debug form,
2,467 lines): identical except three `DefId` numbers, which shift because
new definitions are declared earlier (4262 → 4268, 4631 → 4646 twice;
each a reference to a later-made definition).

Shapes covered, each checked by both binaries with the same outcome:

| Shape | Where |
|---|---|
| Nested in `List`, `Option`, a pair, `Vec` | the 17 examples; `Multi`, `Sized` |
| Nested in nested (`List (List T)`, `Option (List (Pair Nat T))`, `List (Option (List T))`) | `Nest`, `Deep3` |
| Parameters | `Rose a`, `P2 a b`, `Ranked a` |
| Indexed families (one index, two, a repeated index, a fixed index, an index over a parameter's values) | `Ranked`, `Grid`, `Same`, `Len` |
| A field used in a later field's type (`List (Ranked a n)`, `Vec Sized n`) | `Ranked`, `Sized` |
| Proof fields | `Checked`, `nested-data-proof-field*` |
| 0, 1, 2, 3 and 4 hypotheses in one constructor, plain fields between | `Multi` |
| Constructors with no recursive field | `Multi.M0`, `Mostly` |
| A record; one constructor with one field | `Node`, `W` |
| A container of the program, hidden `All`, two parameters | `Crate`/`Bag`, `Box`/`Two` |
| Many constructors | `derive-many-constructors` |

Statements written out by hand and proved by `T.induct` alone also check in
both binaries: `Multi` (five cases, hypotheses in order), `Ranked a`,
`Checked`, `Same`, `Len`.

Not derived at all, before or after (the guard in `derive_nested`, line
289, is untouched): a type in a group of two or more, a type with no
constructors, a type outside `Type`. So "mutual types" and "zero
constructors" have no `T.induct` to compare; `mutual-data-derived`'s
`Bunch` is a single type nested in a member of a group, and is covered. A
type with a function field holding itself (`f: Nat → Fn`) gets no
`T.induct` in either binary.

`examples/accept/indexed-families.sw` derives no induct (no `%induct` line
in its snapshot); its hash snapshot passes unchanged.

## 2. Reduction

`T.induct` is a theorem, so it never unfolded, on main or here: its proof
is sealed, and two proofs of one proposition are the same to the checker
(rule I, docs/core.md "Proof irrelevance"). How its body reduces cannot be
observed. Probe: `Packet.induct motive c1 c2 (Number 1) = c1 1` and the
`Packets [Number 1]` equation are both proved by `byComputing` in both
binaries.

`T.%hyp%induct` is declared not a theorem, as it must be: `%cases%induct`
and `%step%induct` only check because `T.%hyp%induct motive (C args)`
computes to the conjunction. `%step%induct` and `%cases%induct` are
theorems.

Uses of a derived `T.induct` are explicit applications only: `match induct
(f x)` is induction over a function's recursion (`f.induct`), a separate
generator. No file in `aoc/` or `games/` mentions `.induct`; three in
`tools/fmt` do, all function induction. The goal shown inside a case
(`Packet.induct … (items all => ?) p`) is the same text in both binaries.

Everything new goes through `kernel::define_group`, so the kernel checks
each body against its type, and termination of the recursive group. A
mistake in the generator would be a refused type declaration, not an
unsound one; the acceptance risk is covered by the shapes above.

## 3. Hidden names

- A program can't write them: `Packet.%hyp%induct` is `E-PARSE` ("expected
  a field name after `.`"), same as main. User definitions `Packet.hyp`,
  `Packet.step`, `Packet.cases` beside the derived ones: same diagnostics
  in both binaries.
- No collision with the other hidden names: `f.%step` (a `decreasing`
  definition's step) is matched by the suffix `.%step`, which
  `T.%step%induct` doesn't end in; `%hypN` in `cases.rs` names
  hypotheses, not definitions; `T.%D%All` ends in `All`.
- In a probe project, `check`, `search '(x: Multi) → _'`, `doc` (the type
  and the namespace), `uses --unused`, `axioms`, `audit` and `check
  --index -` give byte-identical output from both binaries, with no `%` in
  any of it. `audit` counts 37 generated lemmas in both, so the two new
  theorems aren't counted. These tools already filter on `contains('%')`,
  which they needed for `%m1%induct`.
- Type-mismatch messages that print `Packet.induct`'s type or a wrong
  case: identical, no `%` but the quoted source line.
- Not tested: LSP hover and completion. The new names are bound the way
  `%m1%induct` was (`bind_generated`), so nothing new is exposed to them.

## 4. Hash moves

Exactly 17 snapshots mention `%induct`, and they are the 17 the commit
re-recorded. No other example derives a type's induct: every snapshot with
a `%m{k}%size` line (what a nested type always gets) also has
`%step%induct`; the other 223 snapshots with an `induct` line have function
induction (`Main.grow.induct`) or a capitalised function's (`Main.Nest`,
`Main.Deep`, `Main.Stacked`, `Main.Fam`, `Main.Distinct` there are
definitions: no `%tag` line). No snapshot outside `hash_stability` mentions
the helpers. Within the 17, only induct lines moved (section 1).

## 5. Tests run (worktree, 2 threads, nice 15)

| Command | Result |
|---|---|
| `task test:example NAME=<the 17 by name, nested-data as a prefix>,indexed-families,induct` | 7 passed |
| `task test:hashes NAME=<the same without induct>` (tier all, no updates) | 2 passed (`examples` 34 s, `projects`) |
| `task test:one -- -E 'package(stitchwort-cli) & binary(running) & test(/examples::soundness/)'` | 1 passed |

Not run: the 400×3 timing (the lane's figures are taken as reported), the
new `derive_cost` test, anything broader.

Probe files: `shapes.sw`, `more.sw`, `names.sw`, `reduce2.sw` and the
outputs, in the lane's scratch folder `sw7322r`.
