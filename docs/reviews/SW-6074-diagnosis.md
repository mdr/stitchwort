# SW-6074: why checking AoC 2026 day 5's `explore` evaluates `unseen` in full

Opus diagnosis lane, 5 December 2026, against `bbc3f3795`. Stopped at its first milestone
(28 min): the cause is in the evaluator and the kernel (`crates/core`), not the elaborator.
Nothing merged. The experimental patch is `SW-6074-experiment.patch` beside this note
(not ready: see "What the experiment showed").

## Symptoms (both reproduce with main's binary)

1. `STITCHWORT_JOBS=2 stitchwort check --no-cache Aoc.Year2026.Day05`: 69 s wall, 60 s user;
   "still checking `explore`: over 250,000,000 evaluation steps … unfolding `unseen`".
2. A `match` (or `let Witness …`) on an ∃ in `unseenShrinks`, whose goal is
   `unseen … < unseen …`: `E-RESOURCE` "a value was too large to write out … a call of
   `Nat.LessThan`" after 62 s.

## The cause

`Nat.LessThan m n` is `Nat.leq (Succ m) n = True`, and `Nat.leq` has a native. A native runs
as soon as it has all its arguments, and running it forces any argument that is a glued
call. So reducing `unseen A < unseen B` even to its head computes `unseen B`, a count over
10,000 values. The trigger is the native, not `decreasing` or `match`:

```
theorem a1 ∀ (known: Set Nat) (h: unseen (known.union (grow known)) < unseen known):
    unseen (known.union (grow known)) < unseen known := h
```

takes 23.6 M steps. `big (unseen known) = True` with `big` an ordinary match definition
takes 397; `Nat.leq 1 (unseen known) = True` takes 17.5 M.

Places that compute it (found with `sample` and per-phase step counts):

1. **Evaluator (core):** a native forcing its glued arguments; the elaborator's readers that
   only need a type's head hit it (`number_kind`, `is_dictionary_type`, `body_in`).
2. **Elaborator unifier:** number comparison through `native::compare` forces both sides of
   `1 + call` even when the two calls are identical. The kernel's conversion already uses
   `native::compare_lazily` (SW-1153); the unifier doesn't.
3. **Folded read-back (core):** reading back a native call forces it, in
   `matches_at_once` and in a closed-result check. Part of what breaks the `match` form.
4. **Kernel check of the code generated for `decreasing` (`decreasing_irrel`):**
   `check_app` → `force_type`/`conv` computes `unseen` while checking each `explore`: about
   73 M of `explore`'s 89 M steps, 3-8 s of kernel time per copy. The kernel evaluates
   bodies without gluing, so a fix touches the kernel's evaluation or conversion.

Also unexplained: the real proof of `unseenShrinksWith` takes 28 M steps and 15-45 s of
elaboration, far more time than the steps explain; and the `match` form runs out on a
second, unfolded read-back of the goal in `matching.rs`.

## What the experiment showed

Three changes together: natives left as lazy calls whenever an argument is a glued call;
the unifier on `compare_lazily`; read-back writing an unforced native call as written.

| Probe | Steps before | Steps after |
|---|---|---|
| `a1` (hypothesis as proof) | 23.6 M | 1,609 |
| `match` on an ∃ (`a4`) | 39 M | 4,189 |
| `Nat.leq` form (`a8`) | 17.5 M | 498 |
| `Exists.elim` form (`a3`) | 39.6 M | 3.9 M (one more forcing spot in the unifier) |

On the day 5 copy: `unseenShrinks` 43 M → 4 M, but `explore` still 89 M (the kernel cost,
4 above), the `match` form still fails, and the check still takes about 60 s. Not ready:
the read-back change makes a term depend on whether a call happens to have been computed,
which can differ between a fresh check and a cache replay. No tests or `snap:hashes` run.

Probe projects: the lane's scratch `sw-6074/p1` and `p2` (`Probe/A.sw`); `a1` under a
budget of about 100,000 steps is the smallest regression test for any fix.

## Lane's recommendations

- Natives over glued calls run lazily, so the checker never computes a value inside a type
  unless it takes it apart. Kernel and elaborator evaluation; interacts with SW-6017 and
  SW-6020 (kept native calls), read-back and hashes. As a proposal first, implemented by
  Opus, reviewed by Fable.
- The kernel checks what `decreasing` generates with gluing on, as for kept types (D3680).
  Same proposal.

Findings: the unifier's number comparison should use `compare_lazily` (pays off only with
lazy natives); the `Exists.elim` motive still forces once in the unifier (not located); profile
`unseenShrinksWith`'s 15-45 s separately; the match generalisation's unfolded read-back
needs a folded route for goals with expensive calls.
