# Review of SW-6787 (kernel conv: alike calls by an iterative walk), commit d0f7b1e4f

Paper review: read-only, no builds or tests run. Line numbers are
`crates/core/src/value.rs` at d0f7b1e4f.

## Verdict: sound

The new shortcut only ever answers "equal", and only for two values that
denote the same thing. It adds a call site for a relation the kernel's conv
already trusts in full; it adds no new trusted comparison code. No blocking
concerns. Three non-blocking notes at the end.

## 1. Can `same_value` be true where conv would answer "not convertible"?

No case found. Checked layer by layer, `same_layer` (8986 on) against
`conv_step`'s structural rules (6648 on) and `spine_pairs` (7035):

| Layer | alike requires | conv requires | Result |
|---|---|---|---|
| Sort | `s == t` | `s == t` | same |
| Pi | same icit, marks agree, domains alike, same closure | same icit, domains, codomains (marks not compared, `m1.or(m2)`) | alike is stricter |
| Lam | same icit, marks agree, same closure | `same_closure` first, else bodies under a fresh variable | alike is stricter |
| Data, Ctor | same ids and length, every argument alike | same, but proof parameters and fields skipped | alike is stricter |
| Nat, Chars | equal literal | equal, or by `k + x` form / expansion | alike is stricter (`3` against `Succ 2` is not alike and takes the old path) |
| NatAdd | same `k`, alike rest | by `k + x` forms | alike is stricter |
| Eq, Refl | all three parts alike | same | same |
| Neutral | equal heads, marks agree, spines pairwise: same icit, same projection, and for a `J` the ends, motive and base | equal heads, spines by `spine_pairs` (icit ignored, a `J`'s ends compared only for casts) | alike is stricter |
| Call | same unfolding cell, or same definition and spine pairwise alike; a `J` in a call's spine is never alike | arguments first (`same_spines`) | alike is stricter |
| Resumption | never | - | never alike |

Specific points the brief asked about:

- **Eta, record eta, literals of different representation.** Alike never
  relates different shapes (the final arm of `same_layer` is `false` for
  every mixed pair), so these all fall through to the old path.
- **Universe levels.** `Sort` is compared by `==` in both. `Call` carries
  only a `DefId` (line 56); there are no level arguments to miss.
- **Quotients.** A quotient form is a `Head::Quot`; heads compare by form,
  and its mark is a function of form and arguments (397-428). Spines are
  then compared part by part.
- **Projections.** `Elim::Proj` needs the same type and index in both. A
  projected call has a cell of its own (`project_call`, 4200-4210), so
  "same cell" never relates a call to one of its fields.
- **Same unfolding cell means same call.** Every construction of a
  `Value::Call` either makes a fresh cell (`Rc::default()`) or keeps the
  cell with the spine it was made for; `project_call` is the only one that
  extends a spine and it makes a new cell. `CallMemo` already depends on
  this (its key is the two cell addresses).
- **Proof irrelevance and rule I.** `by_rule_i` (6168) answers "different"
  only when one side is a marked proof and the other is visibly data
  (`Sort`, `Pi`, `Data`, `Eq`, a number, a constructor of a type in `Type`).
  Two alike values are the same variant, and for those variants `is_proof`
  (1138) doesn't read a variable's mark, so an alike pair is never split
  that way. The `reference` tripwire can't fire on an alike pair either.
- **Unknown marks.** `marks_agree` lets Unknown match anything. Conv never
  compares marks itself: head equality ignores them (420-428), and Pi and
  Lam take `m1.or(m2)` for the fresh variable. So an alike pair with an
  unknown mark on one side is one conv's shape rules accept too.
- **Metas.** Compared by id, never looked through (`g` is `None`). Two
  values headed by the same unknown with alike spines are equal under any
  solution, so this is also right when the elaborator calls `conv`; the
  "kernel has none" argument isn't needed.

The stronger fact is that this relation was already trusted. Kernel conv
calls `same_closure` for two lambdas (6665) and for codomains (6269), and
that walk compares environment values with the same `same_layer`,
including its `Call` arm, to any depth. SW-6787 reaches the same code from
one more place.

## 2. Is recording "equal" in the memo safe?

Yes. The key is `(level, cell of a, cell of b)` (6357-6363), looked up only
by those addresses, and the entry holds both values so an address can't be
reused. So a later hit is the same two values at the same level.

Alike doesn't depend on the level or on anything outside the two values,
so the answer recorded is one that holds wherever the pair can be met
again. The one context-dependent thing, a level that is a proof under one
pair of binders and data under another (the SW-4671 F4 worry), concerns a
memo keyed by likeness; this one is keyed by cell identity, and a call
that mentions a binder's fresh variable has a cell made under that binder.
That is the argument the existing record of `Found::Equal` after
`same_spines` already rests on; the shortcut adds no new assumption.

The record is also made with nothing left open: there are no pending
argument comparisons when the walk says "alike".

## 3. Is `nested` balanced?

Yes, on every path I could find:

- `same_spines` (6387-6415) returns before the increment on a length or
  shape mismatch. After it, the loop is inside a closure, so a `?` returns
  into `same` and the decrement always runs.
- The stack guard and the budget end a comparison with an `Err`
  (E-RESOURCE), not a panic, so they go through the same path.
- A real panic unwinds past the decrement, but the memo is a temporary of
  the outermost `conv` (`&mut CallMemo::default()` at 658 and 6147) and is
  dropped by the same unwind. Every `catch_unwind` in the workspace is
  outside `conv` (driver, `elab/src/search.rs:2102`, `module.rs:651`), so
  no memo outlives a panic.

And an imbalance could only change when the walk runs: `nested` is read
only by `alike_calls` (6438), as a gate in front of `same_value`.

## 4. Shortcuts disabled

No effect. `conv_step` reaches `Recursion::Calls` only when
`!shortcuts_disabled()` (6530-6533), so `alike_calls` isn't called at all
then, and `same_value` would return false anyway (8820). The
shortcuts-off mode still compares glued calls by their unfoldings, which
is the reference the equal-only shortcuts are tested against.

## Notes (none blocking)

**N1. "Acceptance can't change" is slightly stronger than what holds.**
What holds is: an alike pair is truly equal, so acceptance can only grow,
and where it grows (a chain that used to end in E-RESOURCE) that is the
purpose. I found no alike pair the old path answers "different" for. The
one place where two alike values can evaluate differently is `Apart`
(397-405): two `Var`s of one level are equal heads whatever numbers each
is known not to be, and a `NumCase` reads that. This is not new (argument
congruence and `same_closure` already equate them), and both are the same
variable in a context where the fact is true. Worth a sentence in the
commit's claim, not a change.

**N2. The walk's cost is uncharged and not quite "d / 32 walks".**
`nested` counts `same_spines` only. Recursion that goes through
`stuck_same` or `stuck_different` (6927, 6964: `conv_with` called
directly) doesn't move it, so a deep comparison through stuck case trees
sits at one value of `nested`: if that is a multiple of 32, every
non-alike call pair on the way is walked. The walk also enters proof
arguments and proof fields, which conv skips. Each pair of cells is walked
at most once per level (the `ArgumentsDiffer` record stops a second try),
and each walk is bounded by the pairs of parts in memory, so this is
bounded work with no budget charge, not a hang; but the budget can no
longer bound it. If it ever shows up in a profile, charging the walk
(`identical_charged`) would fix it at the cost of step counts changing.

**N3. `alike_calls`' doc** says the walk compares "each pair once". That
is true only past the first 64 pairs (`IDENTICAL_UNRECORDED`, 8855).
Harmless.

## Not checked

- The term side of `identical` (`same_term_layer`, `free_variables`): in
  use by kernel conv before this change, and unchanged.
- `native::compare_lazily` and `reread_sum` on alike pairs, beyond noting
  they act on each side alone.
- No test was run; the lane's new test
  (`alike_chains_of_calls_convert_in_the_kernel_under_webkits_guard`) was
  read, not executed.
