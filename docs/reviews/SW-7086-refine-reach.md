# SW-7086 review: case splits skip variables out of the split's reach

Fable paper review, 16 Dec 2026, of `lane/SW-7086` (`fd0d97a71`) against
`main`. Read: the whole diff, `Rebuild` and `Unchanged` in
`crates/core/src/check.rs`, every site that changes `Ctx`'s `env` and
`types`. No builds or tests; probes ran on the two existing release
binaries.

## Verdict

**Merge.** No blocking finding and no failing program. The claim holds: a
variable is skipped only when `Rebuild::substitute` would have returned
its value and type as they were, so the refined context is the same value
for value. The kernel's judgements are untouched, so `docs/core.md` needs
nothing. Two should-fix items guard the argument against later edits;
neither is a defect today.

## Why the claim holds

**Reach implies clean.** `substitution_reach` (core `check.rs:2253`) walks
the same nodes as `Unchanged::look` (`:2910`) with the same refusals:
closures, `NatAdd`, `Resumption`, a `Def`/`Meta`/`Quot` head (all through
the `_ => None` arm), `Zero`/`Succ`-of-number constructors, a variable out
of scope or whose facts differ from the context's (`known_in`, the same
closure `substitute_in` uses). The two things `Unchanged` decides from the
moment of the split are recorded instead of decided: the split variable
(`level`, the highest variable seen plus one, so `level ≤ x` means `x`
isn't mentioned) and gluing (`calls`, tested against `glue.get()` at the
split, `elab check.rs:596`). `Rebuild::visit` builds some nodes directly
(bare and applied variables, constructors, `Data`, `Eq`) and works out
`clean` from the parts; I checked each against `Unchanged` (`clean_var`,
`applied`, `ctor`'s `!number(old)`, `read_back` for the rest, `Chars`
included), so reach ⇒ `clean` ⇒ `v.clone()` returned. Erasure is tested
in both `substitution_reach` and `refine_in` (`keeping`), so a reach
worked out before erasure turned on is not used while it's on.

**Reach stays true over time.** A reach is a fact about one value and the
facts (`Apart`) of the variables that value mentions. Between working it
out and using it the context changes only by:

- a push (`bind_hidden`, `define`, `elab check.rs:1041`, `:1092`): lower
  variables are untouched; the new slot is `Unknown`;
- `reset` (`:804`): truncated with `env`;
- `set_type` (`:960`): that slot is `Unknown`; no variable's facts change;
- wholesale replacement (`set_values`, `narrow`): cleared; the callers that
  still refine by hand (`decide_match.rs:206`, `families.rs:956`) therefore
  lose the cache, which is correct, only slower;
- `restore_values`: the reach saved with those very vectors;
- `Ctx::refined` itself: a split of `x` changes the facts of `x` only
  (every other slot holding its own variable is returned by `identity_in`
  as it is). A value that mentions `x` is never skipped (`level > x`), is
  rebuilt, comes back not clean (`l == x` in `clean_var`/`Unchanged`), and
  its entry becomes `Unknown`. A value that came back clean doesn't
  mention `x`, so its entry is still true. The "forget all if another
  variable's facts changed" test (`:932`) can't fire by this argument; it
  is a cheap belt and braces.

`Frozen`'s field is private to `crates/elab/src/check.rs`, and `reach` is a
private field, so no other file can change the vectors or build a `Ctx`
out of step; the ten sites in `check.rs` that touch `env.0`/`types.0` are
the ones above plus clones. The invariant is "`reach` is empty or as long
as `env`"; a push extends it only when the lengths agree, so an emptied
cache stays empty until `refined` refills it.

**Metavariables, lets, definitions.** A value or type with a metavariable
anywhere (a hole, an unsolved implicit, a deferred `let`'s `?d ctx`
placeholder) or a closure is `Never`, so a later solution can't make a
cached reach stale; `set_type` after solving resets the slot. A cheap
`let`'s value is an ordinary value: `let k := n` holds `Var n`, reach
`n + 1`, so a split of `n` rebuilds it. A folded definition head is
refused, and a glued call is judged by its arguments, exactly as
`Unchanged` does (its unfolding is a closed definition applied to them).
Earlier splits' equations are ordinary hypotheses in `types`.

**Kernel.** `substitute_in` is the old body split into `identity_in` and
`known_in`; same environment, same `Unchanged`, same order. `Rebuild`
keeps its `done` list between values: it is taken, cleared, and put back
only on success, and `start` isn't re-entered, so no value can see
another's parts. `check_case`, `check_num_case` and `determined.rs` call
`substitute_in` as before. `refine_in` and `substitution_reach` are new
`pub` functions in the kernel crate that no checking path calls.

**Soundness.** A wrong skip could only leave the elaborator's context
unrefined where it should be refined; the elaborated term is still
rechecked by the kernel, whose own refinement doesn't use the cache. And
by `Unchanged`'s own doc, soundness of a skip needs only "doesn't mention
`x`", which `level ≤ x` gives regardless of the other conditions.

**One Rebuild for values, types and goal.** Before, each of the three had
its own. Sharing one changes which rebuilt parts are shared by address
(more), never a value: the memo tables are keyed by addresses of the
inputs, which are borrowed for the whole call.

## Probes

`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/f7086/`
(`cmp.sh`; probes in `p/`). Each file: `check --no-cache` output (errors,
`?` goals with their contexts) and `dev term --raw --full --type
--helpers` of every `def`/`theorem`, main's binary against the branch's,
same std. Main's binary (13:47) is a little past the branch point, so
this is not an exact before/after; everything matched anyway.

| Probe | What | Result |
|---|---|---|
| `p/a.sw` | hypotheses before and after split variables, lets with calls, nested constructor/number/text matches, guards, `Fin`/`Vec` clauses, 17 `?` goals | same output, same terms (179 KB) |
| `p/b.sw` | `let k := n` alias then splits of `n` and `k`, a lambda in scope, default-branch `≠` facts used by `byDecision` several splits later, `Vec` indices refined by splits, pairs, 12 goals | same, same (505 KB) |
| `p/c.sw` | an implicit left unsolved across a match (`_a (Some l) t` in the error) | same error text |
| `p/d.sw` | 25 levels of mixed text/number/list matches with five hypotheses and two lets, 31 goals | same, same (6.1 MB) |
| 108 examples (`files.txt`: accept, reject, goals, soundness; names with match/guard/refin/fin/vec/impossible) | | all 108 same on both counts |

## Blocking

None.

## Should fix (in this lane or a follow-up; neither blocks the merge)

1. **Two copies of one predicate, nothing tying them.**
   `substitution_reach` (core `check.rs:2253-2315`) restates
   `Unchanged::look` (`:2910-2964`) by hand. If `Unchanged` later refuses
   something more (it has grown conditions several times: SW-1106,
   SW-2481, the number constructors), `substitution_reach` will go on
   accepting it, and the result is a refined context that differs in
   display or hashes with no test failing, since nothing compares the
   two. Either share the walk (one function, taking "which `x`, or any
   `x` from the level up"), or have `refine_in` check under
   `debug_assertions` that each kept value does come back the same from
   `substitute_same`. The second is five lines and makes every debug test
   run a check of the whole bookkeeping, including `Ctx`'s.
2. **The cache's invariant is spread over nine sites.** Each push, the
   truncate, `set_type` and the three wholesale paths maintain `reach`
   separately in `elab check.rs`. It is right today, and privacy keeps it
   in one file, but a new method that pushes to `env.0` without the
   `reach.len() == env.len()` line leaves the lengths unequal, which
   `refined` reads as "nothing known" (safe), while one that overwrote a
   slot in place (as `set_type` does for types) without resetting the
   entry would be a silent stale skip. A sentence on `Frozen` or on the
   `env` field saying "any new mutation resets `reach`", or the debug
   check of item 1, covers it.

## Nits

- `elab check.rs:932`: by the argument above `facts_changed` is always
  false. The comment says "in practice"; say why it can't happen
  (`identity_in` gives every other variable back as it is) and that the
  test is a safeguard, or make it a `debug_assert!`.
- `crates/elab/src/kernel.rs:531`: "The least level from which…" is the
  level only; the doc should mention `calls` or point at `Reach`.
- `Refined::unchanged` is true for a skipped variable by promise, not by
  check; its doc says "(always, for one kept)", fine, but
  `refine_in`'s doc should say the caller's promise is unchecked in
  release.
- `nesting.rs`: the ceiling of 12 M at depth 150 (2.6 M now, 24.4 M
  before) lets a 4× regression through. 6 M, or a ratio of two depths,
  would hold the line the lane drew.
- `decide_match.rs:206` and `families.rs:956` still refine by hand and so
  drop the cache for their branches; a follow-up could route them through
  `Ctx::refined` (same results, and fewer copies of the three-call
  pattern).
- Not this lane's: `enter_branch`, `guard_arms` and the number arms return
  through `?` between `narrow_refined` and `restore_values` on a budget
  error, leaving the context narrowed. That was so before; the cache
  stays in step with the narrowed vectors, so it adds nothing.

## Not checked

No test was run (paper lane): the lane's step-count test, the soundness
set and the hash snapshots are the verifier's. Erasure-active and
gluing-off refinements were read, not probed; I found no way to reach one
from a small source file.
