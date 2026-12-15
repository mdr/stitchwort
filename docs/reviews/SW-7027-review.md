# SW-7027 review: substituting stuck decision operands

Reviewer: Opus (paper lane), 15 Dec 2026. Diff: `f78fff8c7`, `crates/elab/src/bind.rs`
(the 220 hash snapshots weren't read).

**Verdict: merge with small fixes** (finding 1 is a real hole in the
stated design and has a one-line fix; finding 2 is a recommended
tightening).

## 1. Kernel cost

**Finding 1 (fix): a bare closed constant counts as stuck.**
`stuck` is `size <= 64 && walk(operand)` (bind.rs:415-441), and `walk`
returns `true` for `Term::Def(_)` (bind.rs:428). So an operand that is
just a top-level constant, `part1 == 42` with `def part1: Nat := solve
input`, is "stuck" with no variable anywhere and gets substituted. The
same goes for a constructor or type of such constants (`Some part1`),
since the `Ctor`/`Data` arm only needs its arguments to `walk`. That
contradicts the doc ("a closed call (`solve input`) ... stays bound")
and is the AoC test shape SW-412 was about. The kernel's `eval_step`
evaluates an arity-0 definition's body eagerly unless it is glued
(crates/core/src/value.rs:2500-2531), so whether this costs anything
depends on gluing; it shouldn't depend on that. Fix: require the operand
to mention an open variable at the top, e.g.
`... && on_var(operand, &open_var) && walk(operand, &open_var)`, or
allow `Def` only below an application that already has a variable
argument.

**Finding 2 (recommended): a cheap `let` isn't a variable to the kernel.**
`open_var` accepts any variable that isn't a *costly* let
(bind.rs:418), so a variable bound by a let whose value is `cheap`
(`let xs: List Nat := [400000]`) counts as stuck. In the kernel that
variable has its value in the environment (`Term::Let` evaluates
strictly, value.rs:2604), so `count (sumOf xs)` is not stuck there at
all. Probe (lane binary, `check --no-cache`): `let xs: List Nat :=
[400000]; count (sumOf xs) % 2 == 1 && b` now elaborates to
`((Probe.count (Probe.sumOf xs) % 2).decEq 1).holds && b`, but checked
in 0.51 s against main's 0.53 s, so the kernel didn't force the call in
this case. No cost was measured, but the reasoning "evaluation stops at
the variable" is false for any let. Recommend `open_var` reject every
let-bound variable (`cx.lets.get(level)` is `Some(Some(_))`), which
keeps the rule honest at no measured loss. (A plain `let n := 200000`
is already treated as costly, as the literal isn't `cheap` before its
type settles, so that case stays bound.)

**Finding 3 (note, no change asked): "mentions a variable" isn't "blocked
on it".** `walk` needs some argument of each call to *mention* a
variable, not to be one the call scrutinises. `(List.replicate 1000000
x).length == 1000000` qualifies, and its operand computes a million-cell
list with `x` in it without getting stuck. The same holds for the
lane-named case (a definition that does closed work before using its
argument) and for literal arguments that drive work (`f x 1000000`).
None of this was costly in the probe above, which suggests the kernel
compares such types without forcing the calls, but that's what the
binding of SW-412 existed to avoid having to rely on. Worth a ticket:
one kernel-timing test of a substituted operand that would be expensive
if forced, so a later kernel change that forces it is caught.

**64-node cap**: sensible as a bound on term size (the operand is copied
into both `prop` and the decision, so `into_bool` duplicates it), but it
doesn't bound computation; findings 1-3 are where that's decided. It
repeats `cheap`'s `SMALL` (bind.rs:32, 416); share one constant.

## 2. Correctness

- **Substitution** (bind.rs:161-170): operand `i` is in the outer scope
  and binder `i` is `Var(n-1-i)` (`Shape::build`). Instantiating from
  `i = n-1` down, binder `i` is `Var(0)` with `i` binders still around
  it, so shifting the operand by `i` is right. `stuck` runs after
  `cx.reset(mark)`, so `cx.env.len()` is the operands' scope. Capture-free.
- **`matches_binder`** (bind.rs:445): `Case` and `NumCase` are the only
  term forms holding a variable index instead of a term (core
  `Term`), so it is complete; the range check against `under` is right.
  Motives (`J`) and `as`-patterns are ordinary terms, so substituting
  into them is fine.
- Typing: the decision was found under binders of the operands' types,
  so substituting well-typed operands keeps it well-typed; the dropped
  `Ann` is no longer needed.

## 3. Narrowing (D3688)

None found. Every consumer of a decision already handles the
`Decision::Plain` shape, which the substituted term now has:
`equations.rs:5552` (the bound redex) falls through to the plain
handling above it; `goals.rs:514` refuses a term containing an applied
lambda, so it now accepts more. `matching.rs:5926` (`decided_if`) keys
on `Decidable.elim`'s helper, not the redex. Hidden-equation memo keys
and hashes change with the terms, which is migration cost, not
narrowing. The kernel checking a substituted term is where any
time or memory risk lies (section 1).

## 4. Code quality

`stuck` is clear and in the right place next to `cheap` and
`costly_let`. Nits: its doc says "an application", but it accepts
constructors and bare definitions (finding 1); nested `fn`s with
`&dyn Fn` are fine but `on_var` could be a method on `Term`
(`mentions` exists for one index).
