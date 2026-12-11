# SW-6607 review: run twins for local definitions' `let`s

Commit e7c06ac70 on `lane/SW-6607`. Reviewed by reading the diff and running
the lane's release binary against main's on probe programs (native,
`--machine`, `--js`). Probes: `scratchpad/review-6607/p1.sw` … `p9.sw`, `proj/`.

**Verdict: merge with one fix** (finding 1). The routing gives the same results
as the checked meaning in every probe. The one failure is with `@[tailrec]`.

## How run bodies are guarded (question 2)

`kernel::set_run_body` (`crates/core/src/check.rs`) checks a run body's shape
(arity, case tree, only final declarations) and that it **has the
definition's type**. It does **not** check that it is convertible with the
kernel body: run bodies are trusted, like `implemented_by`. They are never
unfolded by the kernel and are in no hash, so proofs can't be affected, but
what a program prints relies entirely on the routing being right. So
question 1 is the important one.

## Is the value passed the `let`'s value? (question 1)

`Router::find` builds the twin's recorded value for the call's capture
arguments and looks for a `Term::Let` in scope whose value, shifted to the
call's depth, is `same_term` (syntactic, up to names and locations, de
Bruijn indices compared exactly). That is sound when:

- **evaluating a term is deterministic and pure.** True for kernel terms. An
  effectful right-hand side (`let a := ask()`) is a bind, not a `Term::Let`
  (docs/syntax.md, "A `let` whose right-hand side performs an operation …
  is opaque"), so only pure lets are candidates. Probe p4 (an `Ask` handler
  with lets before and after asks, and an effectful local def) routes and
  gives the same answer as main on all three backends.
- **the scope is tracked exactly.** `Router::go` pushes a slot for every
  binder (`Lam`, `Pi`, `Let`, each `Case` branch's fields); `NumCase` binds
  nothing. The match on `Term` is exhaustive, so a new binder form would
  fail to compile rather than slip through. A shift by `depth - p` takes a
  value over `p` binders to the call's context: correct.

Probes run with the same results on main and the lane:

| Probe | Case | Routed? |
|---|---|---|
| p1 `shad` | a `let` shadowed by one of a different value after a call | yes |
| p7 `shadowCap` | **same spelling** `let a := n * 10` inside a lambda whose `n` shadows the owner's | correct (a wrong match would print 63, not 183) |
| p1/p2 `inLam` | `let` inside a lambda depending on its variable | yes |
| p1 `chain` | a `let` depending on a `let` and two parameters | yes |
| p1 `rec` | recursive owner, `let` per owner call | yes |
| p6 | a proof `let` and a function `let` passed to the twin | yes |
| p7 `nested` | `go.inner` using `let`s of both `go` and the owner | yes |
| p9 | `let` only used through the helper, helper not called | no extra work (neither binary evaluates it) |

Proof-typed `let`s become twin parameters (`ProofMark::Unknown` is resolved
by the kernel) and run fine. Type `let`s can't be captured at all
(`not in scope`), so don't arise. A `let` depending on the helper's own
parameters is the helper's, not the owner's, so never passed.

## Findings

### 1. `@[tailrec]` local def called from outside its owner breaks `run --js` (must fix)

`route_run_twins` also routes the helper's **own** run body: there the
re-created `let` is in scope, so `go`'s recursive tail call becomes a call of
`go%run`. `go` is still marked `@[tailrec]`, and the JavaScript backend can't
make a loop of it. Repro (`p5.sw`):

```
def walked (n: Nat): Nat :=
  let step := (0 ..< 3).map (i => i + n % 2) |> .sum
  @[tailrec]
  def go: Nat → Nat → Nat
    | 0, acc => acc
    | Succ k, acc => go k (acc + step)
  go n 0

def outside (n: Nat): Nat := walked.go n n 0
```

Main: `900000 1800006` on all three backends. Lane: native and `--machine`
match, `--js` fails with `[E-INTERNAL] … Main.walked.go is marked
@[tailrec], but the JavaScript backend could not make a loop of it`. The
lane's example only calls `go` from inside the owner, so `go` isn't reachable
there and the bug doesn't show. Std has no local `@[tailrec]` definitions, so
`dev js-tailrec` isn't affected today. `build --js` of an exported owner is
fine, since only reachable code is emitted.

Fix options: don't route a helper's calls to its own twin inside its own run
body when it is `@[tailrec]`, or more simply never route inside the helper's
own (non-twin) body. Either way, add `outside` to
`examples/accept/local-def-let-once.sw` (run under `--js` by the examples'
JS kind, if that kind covers it, or a CLI test) so it fails before the fix.

### 2. A twin left pending if `define_group` fails (minor)

`try_run_twin` calls `declare_helper` and then `define_group`. If
`define_group` returns a non-fatal error, `run_twin` swallows it and the
twin stays `Pending`. `Elaborator::mark` has a debug assertion that no
definition is pending, so in a debug build (the LSP, tests) the next mark
would panic. In release it's a dead declaration. The kernel body is
well-typed by construction, so this is unlikely. Cheap guard: make the
failure fatal, or roll the declaration back.

### 3. Cases it doesn't route (performance only, follow-up ticket)

- A local def inside a `match` arm that uses a `let` from before the `match`
  (p3 `arm`): the `let` is a capture of `%match1`, not a `Let` in the
  helper's body, so `find` fails and the old recomputation stays. Same
  `List.map` count as main (80).
- Mutually recursive local defs (p7 `mutual`): `isOdd` is called 8 times
  with no twin.

Both are correct, just not faster. Worth a ticket if real code hits them.

### 4. Hashes and visibility (question 4)

Each twin is a new hashed declaration (`Main.afterLet.go%run` in
`let-value.snap`; the new snapshot has seven). Owner and helper hashes are
unchanged, since run bodies aren't hashed. The twin's hash depends only on
its kernel type and body, which are built deterministically. `%` in the
path hides it the way `%match` helpers are hidden: `check --index` lists
no `%run`, and `search`, `doc`, uses/reliance/coverage and the audits all
filter on `path.contains('%')`, as they do for `%match`. Users can't write
`%` in a name. `let-value.snap`'s header line changed from
`expression: "lines(session, d, f)"` to `expression: lines`: insta metadata
only, harmless.

### 5. Cache, fallback, termination, cost (questions 3 and 5)

- Check-cache replay keeps the routing: a project run twice from the same
  cache gives the same `List.map` count (28) both times.
- If a routed run body is refused by `set_run_body`, it restores the
  definition's own run body (or none, which means the kernel body). Either
  is correct. A twin whose run body is refused still has a kernel body that
  calls the helper, so it runs correctly but slowly. It is never routed to,
  since it isn't pushed to `run_twins`.
- The twin's kernel body isn't recursive (it applies the helper), so
  termination checking is unaffected. Its run body isn't checked for
  termination, as with every run body.
- Cost: one pass over the run bodies of the declaration's own definitions,
  and only when it made a twin. A declaration without one pays one path
  string and an empty partition. Negligible.

## Tests run

Probes only, each on main and lane × native, `--machine`, `--js`. No cargo
tests (review lane).
