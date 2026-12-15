# SW-7011 review: `byComputing` taken out by its place

Reviewer: Opus paper lane, 15 Dec 2026. Diff `main...lane/SW-7011`
(commit d0d70ab31). I read the code only and ran no probe.

**Verdict: merge with small fixes** (F1 and F2 below; F3 to F5 optional).

## 1. Soundness of the generalisation

The design is right. A proof parameter's type is the domain of the head's
type at position `k`, instantiated with the arguments before it
(`Taken::expected`). So two calls with the same definition and the same
earlier arguments (`same` / `same_shifted`, de Bruijn-aware) want the same
proposition before generalising and after it. Giving them one variable
is therefore exact. What comes after the proof doesn't matter: the type
of position `k` can't depend on later arguments. `place_in` compares
arguments the same way the term-keyed path already did
(`matching.rs:5023`): for an unclosed proof, `same_shifted(mine, theirs,
under, 0)` shifts the match-context term under the binders it is met
under. For a closed one it needs `n == under` and a syntactic `same`. Two
places that look alike under different binder types share the risk the
term-keyed path already had: `used` applies the variable to binders of
the wrong type. The motive check or the kernel rejects that, so it can't
be unsound.

The worry about a "wrong motive" doesn't apply. The kernel checks the
match term against the stated goal, and `motive_checks_now` gates the
attempt. A wrongly placed variable gives an ill-typed motive (rejected)
or a less general one (still sound, since the motive applied to the
scrutinees with `Refl` for the variable has to convert to the goal). With
proof irrelevance (core.md rule I), passing `Refl` for the hidden
variable is fine whatever it proves at the scrutinee.

## 2. Only previously failing matches change

The first loop pass (`by_place = false`, `matching.rs:2703`) is the old
code:

- `Taken.by_place` is `None` everywhere.
- `in_term` keeps the `same_shifted` branch.
- The `seen` check's `None` arm is the old condition.
- `changes` is now tested before `seen`, but both are pure, so that
  reordering makes no difference.

The second pass runs only when the first gave no well-formed motive
**and** some taken proof is `Refl`. So inside `with_proofs_taken` the
gating is strict.

There is one route outside it to know about. At `matching.rs:2614-2621`
(`bind_usual`, the `cases` path), `None` from `with_proofs_taken` used to
fall back to `usual(cx, exprs, None)`, which leaves the motive to the
kernel. A match that `motive_checks_now` called ill-formed but the kernel
accepted through that fallback would now take the by-place binding
instead. Its arms would then see hidden proof variables where they saw
`byComputing`. That seems unlikely, because `motive_checks_now`
type-checks the lifted motive the way the kernel does. Even so, "a term
that checked before is unchanged" isn't guaranteed there. The verifier's
`hash_stability` snapshots will show it if it happens. No change needed.

## 3. Cost

At most one extra `bind_generalised` + `motive_checks_now`, and only on
the failure path when a `Refl` was taken. The arms are elaborated after
`with_proofs_taken` returns, not inside its attempts, so nested proof
matches each pay at most ×2 for their own binding. That's linear, with
no blowup. A small constant cost: `place_in` builds a `spine` Vec for
every `App` subterm it's asked about. That happens in `in_term`, which
`changes` calls per argument per found proof, and in the hook, per
visited term per by-place proof. Checking the head before calling
`spine` would avoid most of it (F5).

## 4. Docs

The new paragraph in `docs/syntax.md` (line 3492) is accurate:

- The retry happens when "one taken out stands for every `byComputing`"
  and the motive is still ill-formed.
- The place is "the call and the arguments before it".
- The example is described correctly.

The place is also the position (`k`). "The arguments before it" implies
that, but see F1, where the code forgets it.

## Findings

**F1 (fix): two `byComputing` arguments of one call are merged or not
both taken.** `matching.rs:5226-5233`. The by-place `seen` test compares
`before` with `zip`, which stops at the shorter list. For `f a Refl Refl`
with proof parameters at positions 1 and 2, the second place
(`before = [a, Refl]`) counts as already seen because the first
(`before = [a]`) zips equal. Add `p.before.len() == taken.before.len()`.
Even then, the hook (`matching.rs:5510-5514` to `at_place`, 5546) handles
a call once, for the first matching proof, and passes every other
argument through `apply_under`. A second `Refl` place in the same call is
never `t` again (the hook matches calls, not bare `Refl`), so it stays
`Refl` and the motive is ill-formed: E-MATCH-MOTIVE. This is incomplete,
not unsound. Fix: in `at_place`, replace argument `j` with the variable
of any by-place proof whose place is `(head, j)` in this call, not only
`p`'s `k`. Or match on the prefix `f a₁…a_k Refl` rather than the whole
spine, so that each place's hook hits its own partial application. A
probe (a definition with two proof parameters, both `byComputing`, whose
types mention the scrutinee) would make a good second example.

**F2 (fix): a by-place proof now pre-empts the scrutinee and the
transport hooks at the call.** `matching.rs:5509-5530`. The hook tries
`self.proofs` first. That was harmless while a proof matched only its
own term, which is never a scrutinee and never an `elim.%match1 …` call.
Now a by-place proof matches the whole call, so:

- with scrutinees `x` and `f x byComputing`, the second scrutinee's
  occurrences become `f v p`, not its own variable, and the arms lose its
  refinement;
- a decided `if`'s `elim.%match1 p a d y n t e`, with `e = Refl` at a
  proof parameter, goes to `at_place` and never reaches `decided_if`
  (`matching.rs:5525`).

Both happen only on the retry pass and are sound, but they can make the
retry fail where it would otherwise succeed, or give weaker arms. Fix:
try the by-place proofs after the `self.exprs` match, and after
`transported` / `decided_if`. Or at least skip `place_in` when `t` is a
scrutinee.

**F3 (minor): an error from `at_place` is dropped.** `matching.rs:5512`
`.ok()` turns an `apply_under` error into "not handled here". The walk
then goes into the call and leaves the `Refl` in place. The other hooks
use the same pattern (`found.ok()`), so it's consistent, and the failure
shows up as E-MATCH-MOTIVE, never as an unsound term. A fatal error
(`undo::fatal`) would be lost, though. Consider propagating fatal errors.

**F4 (minor, comment): `Taken::by_place`'s doc** (`matching.rs:4993-5000`)
says a place is "the same call, with the same arguments before it". It
should also say "at the same position", which F1's fix makes true.

**F5 (perf, optional): `place_in`** (`matching.rs:5012`) could check the
head (`Term::Def(d) if d == head`) and the spine's length while walking
the `App` chain, before allocating the `spine` Vec.

## Tests worth adding

- F1: a definition with two proof parameters, both passed `byComputing`,
  whose types both mention the scrutinee.
- F2: a `match` on two scrutinees where the second is a call holding a
  `byComputing` whose earlier argument is the first.
