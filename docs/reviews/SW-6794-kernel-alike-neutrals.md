# Review of SW-6794 (alike neutral pairs by the iterative walk), commits b16038296, c2f7685f5, de7d5a2e4

Paper review: read-only, no builds or tests run. Line numbers are the
branch's files at de7d5a2e4. Follows
[SW-6787-kernel-alike-conv.md](SW-6787-kernel-alike-conv.md).

## Verdict: merge

No soundness problem found in the kernel or the unifier, and no blocking
finding. The kernel's new arm only answers "equal", only for two values
`same_value` finds alike, and I found no alike pair the old path answers
"different" for. Four non-blocking findings follow (F1 to F4): two about
uncharged work and when walks happen, two about doc wording. None needs
fixing before the merge; F1 and F2 are worth tickets.

## 1. Can the catch-all arm accept a pair that wasn't convertible?

No case found. The arm (`value.rs:6896`) is reached for five kinds of
pair, all two `Value::Neutral`s handed over by `conv_step`: `Folded`,
`Sealed`, `StuckSame`, `Underapplied` (one `Head::Def` in both) and
`StuckDifferent` (two different definitions, where `same_layer` fails at
the heads, so the arm never fires).

The argument has two halves.

**Alike values denote the same thing.** `same_layer`'s `Neutral` arm
(`value.rs:9050` on) asks for equal heads, agreeing marks, spines of one
length, and element by element: applications with the same implicitness
and alike arguments, the same projection (type and index), and for a `J`
the same presence of ends, alike ends (type and both sides), agreeing
result marks, alike motive and base. That is syntactic identity up to
names, unknown marks and a variable's `Apart` facts. Nothing is assumed
about what a head means.

**The old path answers "equal" for every such pair, given the budget.**
By kind, for a pair that is alike:

| Kind | Old path | On an alike pair |
|---|---|---|
| `Folded` | `same_spines`, else unfold both | the spines are alike, so `same_spines` is true |
| `Sealed` | `same_spines` | true |
| `StuckSame` | `same_stuck_trees`: its memo, then the arguments, then the trees | arguments true, so true; the memo can hold "different" only for a pair a comparison found different, which an alike pair never is |
| `Underapplied` | `same_spines`, else eta | true |

`same_spines` on alike spines is `spine_pairs` (which ignores
implicitness and a `J`'s ends, so it asks for less) and then `conv` of
each pair of alike parts, which is the predecessor review's table: every
layer of `same_layer` is at least as strict as `conv_step`'s rule for it.

The forms the brief named:

- **Casts.** A pair of neutrals that both carry a cast with ends never
  reaches `recurse`: the cast arm of `conv_step` (`value.rs:6736`) comes
  before the same-head arm and pushes onto the work list. A cast deeper
  inside an alike pair is compared by the walk with its ends, motive, base
  and result mark, which is more than `spine_pairs` compares. The cast's
  proof (the spine before the `J`) is compared by the walk and skipped by
  conv; stricter again.
- **Projections.** Same type and index on both sides, in both the walk and
  `spine_pairs`.
- **Case-tree eliminations.** A stuck call is a `Neutral` with a `Def`
  head and its arguments; the `case` it is stuck on is not in the value,
  it is the definition's body, the same for one `DefId`. So alike stuck
  calls have the same residual tree applied to alike arguments.
- **Folded and hidden opaque.** Whether a definition is folded, sealed or
  transparent is read from the environment by `DefId`, the same answer
  for both sides. An alike pair is equal whichever way the head is later
  treated, so the "body being seen only ever adds equalities" argument
  for `Sealed` is not disturbed.
- **Partial applications.** Same length is required, so `f a` is never
  alike to `f a b`, and eta is left to the old path.
- **Metas.** The kernel has none. When the elaborator calls `conv`, an
  unknown is compared by id and not looked through. `conv_step` forces a
  solved unknown only at the head of the pair in hand, and the parts of
  an alike pair no longer come through it; that is fine, since the same
  unknown under alike spines is equal under any solution.
- **Type annotations and universes.** A neutral carries neither. `Sort`
  is compared by `==`. Terms inside closures are compared with their
  annotations (`same_term_layer`).
- **Implicitness.** The walk requires it equal; conv ignores it.
- **Recorded facts (N1).** Head equality ignores a variable's `Apart`
  set and its mark, and `same_layer` adds only the mark check. So `f x`
  with `x` known not to be 0 is alike to `f x` without the fact. The old
  path equates them too (`h1 == h2` and then the spines), and both are
  one variable in one context. No new acceptance.
- **Rule I.** `by_rule_i` runs in `conv_step` before any `Recurse` is
  returned, so the arm is reached only for pairs rule I had nothing to
  say about. Inside an alike pair the old path would meet rule I on
  pairs of the same variant, where it answers "equal" or nothing.

**Shortcuts off.** `same_value` is false with shortcuts disabled
(`value.rs:8838`), so the arm never fires and the reference mode compares
these pairs as before. The arm doesn't write to `CallMemo`.

One thing the lane's wording gets slightly wrong, as N1 did for SW-6787:
acceptance can grow, where the old path ran out of stack or budget. That
is the purpose and it is sound.

## 2. Moving `nested` in `stuck_same` and `stuck_different`

Right, and balanced.

- **Balance.** Both functions increment, bind `same_stuck_trees`' result
  without a `?`, decrement, and return it (`value.rs:6940-6966`,
  `6985-6997`). An `Err` passes through the binding. A panic drops the
  memo with the outermost `conv`, as before.
- **No skipping.** Every `conv_with` inside a comparison is called from
  one of three places (`value.rs:6406`, `6963`, `6994`), and each is
  inside exactly one increment. So `nested` goes up by one per level of
  Rust recursion, and every pair handed to `recurse` asks `alike` at the
  depth it is at. The count meets every multiple of 32 on the way down
  any path.
- **No double count.** `stuck_same` compares its arguments through the
  `same` closure, not through `same_spines`, so one level is one
  increment.
- **Values the walk mishandles.** None: `same_value` is total, evaluates
  nothing, keeps its own work list and answers `false` for a resumption
  or any mixed pair. `nested` is read only by `alike`, so a wrong count
  could only change when a walk runs, never an answer.

## 3. The unifier

`alike_stuck` cannot claim two terms unify when they don't.

- **A meta inside a stuck spine.** `same_value` passes no `Ev`, so a meta
  is compared by id and never looked through. Alike-ness therefore
  assumes nothing about how a meta is solved: the same unknown stands at
  the same place on both sides, and any solution gives equal terms.
  `f ?1` against `f ?2` is not alike even with `?1 := ?2` recorded, and
  goes the old way.
- **Nothing is solved, nothing is lost.** Returning `true` early skips
  the spine comparison, `note_lossy` and the trail bookkeeping. On an
  alike pair those would solve nothing, so there is nothing to note or
  undo.
- **Acceptance can grow in one more way.** In the "stuck on an unknown"
  branch (`unify.rs:2892`), the old path ran the spines in `nested`,
  where a pair stuck on a pending unknown fails the run and the calls are
  put aside. An alike pair is now answered "equal" at once. That is
  correct (they are equal whatever fills the placeholder) and the kernel
  checks the result either way.
- **`nested_runs` as a depth measure.** It is set by a `ScopedCell` guard
  in `nested` and `nested_traced`, so it is restored on every exit,
  including `?` and unwinding. Each way the unifier recurses adds one:
  `unify_in` for a call's arguments and tree leaves, and the direct
  `nested(run(..))` sites. It is sound as a gate because it only decides
  when to walk. Its limits are F2.

## 4. Docs

`docs/core.md` rule C says what the kernel does: which pairs, the name
`value::alike`, "every 32 levels of nested argument and case-tree
comparisons and at the top". The doc comments on `CallMemo.nested`,
`ALIKE_EVERY` and `alike` match the code, and N3's "each pair once" is
fixed. Two wording points are F3 and F4.

## Findings (none blocking)

**F1. Low, performance. A neutral pair that is not alike can be walked
again every time it is met (`value.rs:6896`).** For glued calls, the
`ArgumentsDiffer` record stops a second walk of one pair. The new arm
records nothing, and it runs before `same_stuck_trees` consults its memo.
The walk also takes a spine's parts last first (its work list is a
stack), where conv takes them first first. So for two stuck calls
`ignoresFirst 1 big` against `ignoresFirst 2 big'`, with `big` and `big'`
alike but built separately, each meeting at a stride depth (depth 0 is
the common one) walks all of `big` before finding `1` against `2`, then
answers from the tree memo. The work is uncharged, so the budget doesn't
bound it: `k` meetings cost `k` times the size of `big` in memory. This
is N2's second half, which the lane didn't claim to fix, made a little
wider. It is bounded and contrived, not a hang. Options if it shows in a
profile: charge the walk (`identical_charged`, step counts change), or
ask `alike` after the tree memo's lookup.

**F2. Low, completeness. The unifier asks only at some of the places
`nested_runs` moves (`unify.rs:2289-2335`).** `alike_depth`'s doc says the
count "meets every multiple of `ALIKE_EVERY` on the way down", which is
true of the count, but a walk needs an asking point at that depth. Five
`nested` sites recurse without asking: a folded call against a count of
`Succ`s (`2514-2521`), a pending placeholder applied twice (`2623`), a
field of a call kept by name (`3039`), and the two record-parameter
tries (`3855`, `3937`). A chain that alternates an asking level with one
of these moves two per asking point; entered at an odd depth (inside one
`unify_in`, say) it asks only at odd depths and never walks. Then it
behaves as before the lane: a recursion a level. For glued calls this is
a small step back from `argument_checks`, which moved once per call
level whatever lay between. I have no concrete program for it; a chain
like `f ((f (…)).field)` with the field kept by name is where I'd look.
The kernel doesn't have this gap (section 2).

**F3. Trivial, doc. `alike_stuck`'s doc lists "a variable or unknown
applied" (`unify.rs:2326`)**, but none of its four call sites can be
reached with such a head: each needs a `Head::Def` (a sealed
definition, the `matches!(h1, Head::Def(_))` guard, `opens_by_tree`, or
`underapplied`, which reads a definition's body). Variable and unknown
heads go to the work list.

**F4. Trivial, doc. `alike`'s `d² / 64` bound is for one chain
(`value.rs:6436-6444`).** At a stride depth every neutral pair handed to
`recurse` is walked, not one per depth, so the bound for a comparison
that branches is the pairs met at stride depths times their sizes. The
sentence "it can't make a comparison run out where it didn't" is true of
budget and stack, not of time (F1).

## Not checked

- No test was run. The new test
  (`alike_chains_of_opaque_calls_convert_under_webkits_guard`) was read,
  not executed.
- `TreeMemo::enter`'s side effects, beyond noting that skipping it for an
  alike pair leaves nothing open.
- That the unifier's other callers of `nested` can't be entered in a way
  that leaves `nested_runs` unbalanced: the guard makes that structural,
  and I didn't trace the callers.
- The four `Attempt` destructurings that ignore `nested_runs`: they
  ignore `argument_checks` the same way, and I took that as the pattern.

## Working friction

- The brief's "N2" covered only the stride half of my earlier N2 (the
  note also said the walk is uncharged and enters proof arguments). It
  took a few minutes to see which half the lane claimed. A brief line
  such as "N2's stride half; charging the walk is out of scope" would
  have settled it.
- An unquoted `--include=*.rs` failed in zsh once (the rule is in
  `CLAUDE.md`; my slip, under a minute).
- Otherwise none.
