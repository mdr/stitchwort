# SW-7095 review: a `let`-bound call keeps its result places

This is an Opus review of `lane/SW-7095` (25016f526, board commit
857d50e62), done on 16 Dec 2026 against `main` at 44b3cae0e. The branch
point is b6b259349.

The change: before, a `let` was judged on its bound value as a whole. Now,
when that whole judgement fails and the value is a direct call whose
summary result is `Res::From`, `split_result`
(`crates/elab/src/consume.rs:2423`) judges the call once for each first
step of its result positions. It stores the results as
`Own::Split(Vec<(Step, Judged)>)` (`consume.rs:905`). In `judge`'s `Var`
case (`consume.rs:2215`), a path into the variable needs only the entries
for its first step. In `owned` (`consume.rs:2468`), a whole use needs all
of them.

To test it, I ran probes with the lane's saved before and after binaries
(`scratchpad/SW-7095/before`, `after`). For each probe I took `check`'s
warnings, the `grow.time` value (through `eval` of a `tm` definition) and
the machine's copies (`run --machine --profile`). The probes are in
`scratchpad/r7095/` (`run.sh NAME…`). Every probe shares this header:

```
type Duo = { left: Array Nat, right: Array Nat }
def duo (l: Array Nat) (r: Array Nat): Duo := { left = l, right = r }
def main(): {IO} () := IO.print "${grow (Array.replicate 50 0) (Array.replicate 50 0)}"
```

## Verdict

**Merge.** I found no undercharge. I wrote 35 probes covering the shapes
the brief lists, and in every one the after binary charges a copy wherever
the machine makes one. Where they differ, the binary over-charges, which
is a lost precision and never an undercharge. The time function and the
machine agree on every probe whose time I evaluated. The gain also reaches
further than the ticket's case: a `match` on the let-bound value (when the
`match` is lifted) and a whole-value argument to a callee that changes one
of its fields both go in place now. The findings below are precision
follow-ups and one doc line.

### Why it is sound

Each entry is `judge(v, [step], end(v))`. That is the judgement the
analysis already makes for the call written in place of the variable
(SW-7087's direct-call path). It uses the `let`'s own cut, which is
earlier than the use, so it is stricter. The use of the variable then goes
through the same `last_use` check, with the same path, that an
`Own::Roots` variable gets.

What makes taking the parts apart safe is that a `Res::From` result never
aliases one array under two first steps:

- **Inside the callee.** A result that put one source in two places fails
  the callee's own tail judgement, since the second use is `UsedLater`, so
  the result becomes `Res::Unknown`.
- **At the call site.** `duo l l` fails the left entry, because the other
  argument is an earlier plain use of `l`. The lane's `leftLetSame` test
  covers this.

A position with no entry is fresh in the summary. A path through it gives
`Ok([])`, as `meet`'s `Apart` does for the direct call. A source at the
whole result (`at = []`) makes `split_result` return `None`
(`at.first()?`). Recursive groups read the summaries as they stand in the
current round, as the whole judgement does. A group that doesn't settle
is analysed with nothing owned, and its summaries are opaque.

## Probes: soundness

Columns: the warning before → after, the `.time` before → after, and the
machine's copies (identical on both binaries).

| Probe (shape) | Warning | `.time` | Machine |
|---|---|---|---|
| `letform`: `let o := duo l r; (o.left.push 1).size + r.size` | copy → none | 57 → 7 | 0 |
| `lshared`: as above, `+ l.size` later | copy → copy | 59 → 59 | 1 |
| `passLeft`: `o` passed whole to `bumpLeft` (changes `.left`), `r` later | copy → none | 61 → 10 | 0 |
| `passRight`: same with `bumpRight`, `r` later | copy → copy | 61 → 61 | 1 |
| `passLeftUse`: `(bumpLeft o)…` then `o.right.size` | copy → none | – | 0 |
| `passLeftUseL`: `(bumpLeft o)…` then `o.left.size` | copy → copy (now LiveRecord) | – | 1 |
| `captured`: `[1, 2].map (x => (o.left.push x).size)` | copy → copy (now Captured) | – | 2 |
| `rebound`: `let p := o; p.left.push 1` | copy → copy | – | 0 (precision, S2) |
| `reboundR`: `let p := o; p.right.push 1`, `r` later | copy → copy | – | 1 |
| `projLet`: `let a := o.left; a.push 1` | copy → copy | – | 0 (precision, S1) |
| `projLetR`: `let a := o.right; a.push 1`, `r` later | copy → copy | – | 1 |
| `matched`: `match o with \| { left, right } => (left.push 1)…` | copy → none | 59 → 8 | 0 |
| `matchedR`: the same pushing `right`, `r` later | copy → copy | 59 → 59 | 1 |
| `ifArms2`: `if b then (o.left.push 1)… else (o.right.push 1)…`, `r` later | both → right arm only | 167 → 117 | 1 (`pick False`) |
| `returned`: `mk` returns `o` whole; caller pushes `.right`, `r` later | copy → copy | – | 1 |
| `returnedLs`: `mkL` returns `o.left`; caller pushes it, `l` later | copy → copy | – | 1 |
| `quadL`: `quad l r c d`, `q.left.left.push`, `r` (at `.left.right`) later | copy → copy | – | 0 (precision, S3) |
| `quadRL`: `quad c r l d`, `q.right.left.push` and `q.left.right.push`, `r` later | both → `.left.right` only | 125 → 75 | 1 |
| `swapN`: recursive `swapN 3 l r` (odd swaps put `r` at `.left`), push `.left`, `r` later | copy → copy | – | 1 |
| `swapN2`: `swapN 2` (even swaps put `l` at `.left`) | copy → copy | – | 0 (the summary joins both arms) |
| `lamRes`: `both (x => x) r l` (`.left = f a`), push `.left`, `r` later | copy → copy | 57 → 57 | 1 |
| `lamRes2`: `both (x => x) l r`, same | copy → none | 57 → 7 | 0 |
| `lamRes3`: `both (x => r) l r` (the lambda captures `r`) | copy → copy | – | 1 |
| `pPair`: `let p := duo l r; let o := duo p.left p.right; o.left.push`, `r` later | copy → none | – | 0 |
| `pPairR`: `duo p.right p.left`, same | copy → copy | – | 1 |
| `nested`: `let q := duo o.left fresh`, `q.left.push`, then `o.right`, `r` | copy → none | – | 0 |
| `nested2`: `let q := duo o.left o.right`, push both, `r` later | both → `.right` only | – | 1 |
| `ctorL`: `type Two = \| MkTwo l r`, `match o with \| MkTwo a b => (a.push 1)…` | copy → none | 59 → 8 | 0 |
| `ctorR`: same pushing `b`, `r` later | copy → copy | 59 → 59 | 1 |
| `sumA`: `pick b l r: Either2` (`A l` or `B r`), push in the `A` arm, `r` later | copy → none | 115 → 64 | 0 |
| `sumB`: push in the `B` arm, `go False … r` | copy → copy | 115 → 115 | 1 |
| `myFold` with `o` as the accumulator (`foldAcc`, `foldAccR`, `foldAccSwap`) | copy → copy | – | 0 / 1 / 1 |
| `apply1 o (d => (d.left.push 1).size)` (`cbL`) and the right-hand version (`cbR`) | copy → copy | – | 0 / 1 |
| recursive `build` with `let o := build k l r` (`recA`, `recB`, `recC`) | copy → copy ("doesn't own it") | – | 0 / 1 / 1 |

On time and the counter: `f.time` (`time.rs:3251`, `:3731`) and the
reference counter (`core/src/reference.rs:279`, its `SiteCharge`s) both
read the same per-site verdicts. A new `Own` variant only changes those
verdicts, so the two agree by construction. Where I evaluated
`grow.time`, each drop is 50, one 50-element copy no longer charged, and
it happens exactly where the machine makes no copy.

## Blocking

None.

## Should fix

**S1. A field bound with `let` loses the split** (`consume.rs:2475`,
`owned`'s `Own::Proj` arm). Take `let o := duo l r; let a := o.left;
(a.push 1).size + r.size` (`projLet`). It still warns, with a time of
57, while the machine makes 0 copies. The cause is that `Own::Proj` calls
`self.owned(at_level, …)` on the record, and for a `Split` record that
now requires every part. The fix is small. When the source slot is a
`Split`, take only the entries for `Step::Field(j)` (the same filter as
`judge`'s, `consume.rs:2217`), and keep the `last_use` and `follow` that
are there now.

`Own::Field` (`consume.rs:2489`, a record field matched in a `case` that
isn't lifted) has the same gap. Its `step` is computed just below and is
the filter key.

A record pattern in a `let` has the same gap: `let { left = a, right =
b } := o; (a.push 1).size + r.size` (`recPat`) still copies, and the
machine makes 0. That pattern is the most common way a programmer would
take the ticket's value apart, so S1 is worth doing in this lane or right
after it. The probes for it are in `scratchpad/r7095/`: `projLet.sw` and
`recPat.sw` should go in place, and `projLetR.sw` is the control, which
must still copy.

**S2. The module doc's ownership line is out of date**
(`consume.rs:27-28`). It says "a `let` is owned when its value is a last
use or fresh". Add: "or, for a call whose result places its sources by
field or constructor, part by part, by each position's first step
(`Own::Split`)".

## Nits

**N1.** The "all entries" fold appears twice: `owned`'s `Split` arm
(`consume.rs:2468-2474`) and `judge`'s filter (`consume.rs:2217-2223`). A
helper, `fn split_roots(parts: &[(Step, Judged)], step: Option<Step>) ->
Judged`, would make the two the same code, and S1's two call sites would
reuse it.

**N2.** `split_result` copies the guards on `judge`'s `App` path (glue,
`if`, arity, `analysable`) but not its earlier exits
(`result_holds_nothing`, `projection_field`, `native_returns_fresh`).
That's harmless: those exits succeed as a whole, so `split_result` is
never reached for them, or else they route `judge(v, [step])` the same
way. One line in the doc comment saying "only reached when the whole
judgement failed" would save the next reader the check.

**N3.** Other binders are still judged whole: `Glue::Let` (a row
`bindIn`, `consume.rs:1452-1460`) and the `let`s in `lambda_round`
(`consume.rs:2168-2179`). That is consistent and conservative. Worth a
backlog line if the do-notation form of the ticket's example matters.

**N4.** Rebinding, `let p := o` (`rebound`), gives `Own::No`, because the
value is a `Var`, not a call. It's rare, and the analysis could copy
`env[level].own` for a bare variable. It isn't worth it now.

## Precision gaps found (file as tickets if wanted)

- **First step only** (`quadL`). With `q = quad l r c d`,
  `q.left.left.push` still copies when `r` (at `.left.right`) is shared.
  Keying entries by the whole position instead of the first step would
  fix it. That is SW-7087's per-position judgement carried through the
  variable. Low value until a program needs it.
- **Callback hands judge the whole argument** (`cbL`). This one is
  already on `main`, and the direct form `apply1 (duo l r) (d =>
  (d.left.push 1).size) + r.size` copies too. `passed_to`/`hands` don't
  narrow by the path the callback changes, so one shared field fails the
  callback's whole parameter. It is the same class as S1 of the SW-7094
  review (hands lose positions).
- **A recursive `build` that rebuilds from `let o := build k l r`**
  (`recA`) reports "this definition doesn't own it" on both binaries: the
  group doesn't settle or isn't owned, and the machine makes 0 copies.
  That is outside this lane. Worth a look on its own if it shows up in
  AoC.
