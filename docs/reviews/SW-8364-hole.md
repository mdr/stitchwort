# Review: a `_` in what a named `match` is on (SW-8364)

A fresh reader's attempt to break c9e29acbe7 (`crates/elab/src/matching/near.rs`, `solve_holes`), 25 Dec 2026. "Before" is batch-62 at 3fe963d3d0. Both compilers read this branch's library.

**Verdict: don't merge c9e29acbe7. Merge after findings 1 to 3 are mended and their programs are examples.** The claim "nothing accepted before is refused, and no accepted term changes" is false in both halves. The rest held: where nothing is waiting, the hole is the call one would write.

## Findings

### 1. A `_` that a put-aside row comparison settles is refused, or solved as something else

`solve_holes` looks at the queue, the obligations and the older unknowns. It doesn't look at `attempt.row_constraints`: comparisons of ability rows put aside (`rows::postpone`) and tried again at the end (`auto.rs`, `solve_obligations_in_rounds`). Accepted before, now `E-UNSOLVED` "nothing in the goal fits this":

```sw
import Std.Effect (Effects)
import Std (Nat, Bool)
def Fam (n: Nat): Type := match n with
  | 0 => Nat
  | Succ _ => Bool
type RowIs (e: Effects) = | MkRow (n: Nat)
def IsRow [e: Effects] (f: Nat → {e} Nat): Type := RowIs e
def plain (i: Nat): Nat := i
def run [e: Effects] (n: Nat) (g: () → {e} Fam n) (r: RowIs e) (k: Nat): Bool := n == k
theorem a ∀ (n k: Nat) (v: Fam n) (pure: IsRow plain): (n == k) = True ∨ (n == k) = False :=
  match h: run _ (() => v) pure k with
    | True => Inl h
    | False => Inr h
```

With `Fam (tag n: Nat)`, which ignores its tag, and `v: Fam s n`, the comparison says that the `_` is `s`. If the goal also has `run t n (() => v) pure k`, the look takes `t`, and arms accepted before fail (program 71). So the solution comes too early too, not only the error.

### 2. A `_` in a `rewrite` rule is refused

Every `_` in a rule is logged in `decl.hole_log` and becomes a premise that `rewrite` proves after it has read the rule. The look comes first. Accepted before, refused now:

```sw
import Std (Nat, Bool, List)
def at (xs: List Nat) (i: Nat) (ok: i < xs.length): Bool := i == 0
theorem a ∀ (xs: List Nat) (i a b: Nat) (ok: i < xs.length) (lemma: ∀ (t: Bool) => at xs i ok = t → a = b): a + 0 = b + 0 :=
  rewrite ((match h: at xs i _ with
    | True => lemma True h
    | False => lemma False h): a = b) then byComputing
```

The same with `at xs _ _`, where proving the premise also says the number (program 76).

### 3. An accepted term changes

Both compilers accept this, with different terms and hashes:

```sw
import Std.Effect (Effects)
import Std (Nat, Bool)
def Fam (n: Nat): Type := match n with
  | 0 => Nat
  | Succ _ => Bool
def runs [e: Effects] (n: Nat) (g: Nat → {e} Fam n) (h: Nat → {e} Nat) (k: Nat): {e} Bool := n == k
theorem a ∀ (n k: Nat) (v: Nat → Fam n): (n == k) = True ∨ (n == k) = False :=
  match h: runs _ v (i => i) k with
    | True => Inl h
    | False => Inr h
```

| | `a` (`dev term --core`) | `a.%match1` |
|---|---|---|
| Before | `a.%match1 n k v (runs n v (i => i) k) Refl` | `2b3eb9f8…` |
| Now | `let scrutinee := runs n v (i => i) k; a.%match1 n k v scrutinee Refl` | `7c1d806e…` |

Probably finding 1's cause: a row is put aside, the early error is caught, and the `match` is made another way. I didn't trace it. An accepted verdict hides it, so its example needs a hash snapshot.

### 4. Two calls fit, and one is taken (a new acceptance only)

The look opens at most 64 calls (`unfold_path::MAX_TRIES`) and then stops without saying so. A goal of 70 calls that each hide one, then `look True n` and `hides n` (which is `look False n`), is accepted with `_` as `True`. With 10 such calls, or with those two first, it is `E-UNSOLVED` with both shown (program 98b). It was refused before, and the equation says what was taken. A look that stopped early should count as one that gave up.

### 5. Smaller

- **Automatic arguments.** `match h: small _ x`, where `small` has an `[auto h: 0 < 3]`, gets the old error though the goal has the one call: the argument is still an obligation. Safe, but `docs/syntax.md` promises more.
- **Comparisons.** `match h: _ < m` and `match h: _ == m` aren't solved from a goal that has `n < m` or `n == m` (56), and get the old error. The docs don't say so.
- **A solved `_` in a warning.** `W-MATCH-NOT-FOUND` says "looked for `two _n k`" after the `_` was solved (20). The compiler before has it for other solved unknowns.
- **Older, not this change.** A local `def` beside a named `match` whose `_` is settled only once the `def` is lifted gives `E-DUPLICATE`, "`a.upBy` is the name of a local definition and of a declaration", in both compilers (42, 43, 45).

## What can settle an unknown later

For the mend, from reading; the first five have programs here.

| Where | Looked at by c9e29acbe7 |
|---|---|
| `attempt.obligations` | yes |
| `attempt.queue` | yes |
| `attempt.row_constraints` | no: findings 1 and 3 |
| `decl.hole_log`, while it is `Some` | no: finding 2 |
| `attempt.awaiting_helpers` | no; 15, 16, 35, 36, 37, 48 agree, so caution only |
| `attempt.row_metas`, set to the empty row at the end | no |
| An unknown's `fallback`, taken at the last zonk | no; a waiting `match` was reported by then |

The look's own comparison (`Search::fit`) should refuse a call whose comparison adds to any of them, as it does for the queue. Comparing lengths isn't enough: `Elaborator::retry` takes entries out and puts back what is left, so one settled and one added look like none.

## Programs

Exit 0 is accepted. "Same" is the same verdict and the same places.

| | Program | Before | c9e29acbe7 | |
|---|---|---|---|---|
| 01, 02 | row unknown, the family a variable | E-UNSOLVED | same | right |
| 03, 04, 05, 40, 41 | the scrutinee's own row still unknown | E-UNSOLVED | E-UNSOLVED at the `_` | right |
| 06 | `[e := _]`, a row written `_` | E-UNSOLVED | same | right |
| 07 | the type beside `_` holds an `if` | E-REFL | same | right |
| 08, 10 | `_` settled by `byComputing`; by an `auto` proof | accepted | accepted, 10 same term | right |
| 09 | `isIt _ 3`, a literal | E-UNSOLVED | same | right |
| 11, 12 | lambda as the function; late record literal | E-UNSOLVED | same | right |
| 13, 29 | `_` settled by its neighbour's type; an untyped lambda in a `let` | E-REFL; E-CANNOT-INFER | same | right |
| 14, 88 | `_` for a proof, outside a rule | E-UNSOLVED | same | right |
| 42, 43, 45 | a local `def` in the type beside it | E-DUPLICATE | same | older (5) |
| 15, 16, 17, 35, 36, 37, 44, 46, 48, 49 | comparisons with a `match` not lifted yet | accepted | accepted, same terms | right |
| 18, 26, 32, 33, 34, 38, 39 | row or type settled by an outer call | E-UNSOLVED | same | right |
| 19 | parameter's type from a later argument | accepted | accepted | right |
| 20 | one arm | E-UNSOLVED | accepted | right |
| 21, 50, 52, 55 | `if h: … _ …`, which reads its arms first | as each | same; 55 same term | right |
| 22, 91 `viaLet` | the goal isn't about the call | E-UNSOLVED | same | right |
| 23 | `[]: List _` | E-UNSOLVED | same | right |
| 24 `b`, 83 | the call only in a hypothesis | E-UNSOLVED | E-UNSOLVED | right |
| 25 `b`, 80 | the call only under a binder, with its variable | E-UNSOLVED | E-UNSOLVED | right |
| 27, 28, 63, 65 | settled by types beside it | accepted | accepted, same terms | right |
| 30 `b` | a second scrutinee beside it | E-UNSOLVED | accepted | right |
| 31 | a goal over the step limit | E-UNSOLVED | same | right |
| 51, 53, 57 `a` | only an arm says what `_` is | E-UNSOLVED | E-UNSOLVED | right |
| 56 | `_ < m`, `_ == m` | E-UNSOLVED | same | gap (5) |
| 60, 61, 62, 64 | rows settled outside the scrutinee | E-UNSOLVED | E-UNSOLVED | right |
| 66 `named` | the row given by the next argument, no lambda | accepted | accepted | right |
| 67 (five), 70 | the same, with a lambda or a list | accepted | E-UNSOLVED | **wrong (1)** |
| 71 | the goal has another call that fits | accepted | E-TYPE-MISMATCH | **wrong (1)** |
| 72 | effect-polymorphic call | accepted | accepted, other term | **wrong (3)** |
| 73, 74, 76 | in a `rewrite` rule | accepted | E-UNSOLVED | **wrong (2)** |
| 81 | one call outside a binder, one under it | E-UNSOLVED | accepted, the outer | right |
| 82 | under a binder, without its variable | E-UNSOLVED | accepted | right |
| 84 | goal and hypothesis differ | E-UNSOLVED | accepted, the goal's | right |
| 85 | `True` and `True && True`; two that differ but are equal | E-UNSOLVED | accepted; E-UNSOLVED | right |
| 86 | nested, inside the arms | E-UNSOLVED | accepted | right |
| 87 | beside an `auto` argument | E-UNSOLVED | same | gap (5) |
| 89 | beside a `?`; a `?` in an arm | E-UNSOLVED | `b` E-UNSOLVED, `c` a goal | right |
| 90 `b`, `c`, 91 `goalUnknown` | after `rewrite`, in `cases`, in a lemma's lambda | E-UNSOLVED | accepted | right |
| 95, 96, 97 | 3 and 12 nested `match`es that fail and are checked again | accepted | accepted, no slower | right |
| 98, 98b | two calls, one hidden among 10 or 70 | E-UNSOLVED | E-UNSOLVED, but 98b with 70 accepted | **wrong (4)** |
| 99 | inner call, function variable, method, field, two scrutinees | E-UNSOLVED | accepted; ambiguous one refused | right |

In std, `aoc/`, `games/`, `tools/` and `examples/` a search of single lines found no named `match` with a `_` argument except this change's own examples, so the existing hashes can't show findings 1 to 3.

## Not looked at

- The mend, and the second check of `byFacts` (SW-8340), which this build hasn't got. Two programs for it are in the scratch folder, `second-check/s1-…` and `s2-…`. Both should be accepted with it, `s1` with the `_` as `b`.
- `sql-match-hole.sw` with the compiler before. The hash snapshots, the whole library, `aoc/` and `games/rogue`.
- The note (SW-8363), except for its time in 95 to 97.
