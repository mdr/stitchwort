# Proposal: a `match` generalises the proofs written in its goal

SW-6881, 13 Dec 2026 (Opus paper lane; from SW-6871's finding). No code
was changed. Claims are marked **[measured]** (run with the release binary
at `4f68019d1` on a small file, §1), **[checked]** (read in the source or
the docs), **[inferred]**, **[cited]** (another system's docs or source, fetched today,
§11) or **[estimated]**.

## Summary

**The problem.** A `match` on an expression replaces it by a variable
throughout the goal, and copies every variable in scope whose type mentions
it, with the type replaced too. A *proof written inside the goal* gets
neither treatment. In

```
theorem withTerm ∀ (f: Nat → Option Nat) (h: ∀ (k: Nat) => f k ≠ None) (n: Nat):
    Some ((f n).get (h n)) = f n :=
  match returned: f n with
    | Some _ => byComputing
    | None => Void.impossible (h n returned)
```

`match returned: f n` turns the goal into `Some (x.get (h n)) = x`, where
`x.get` wants a proof of `x ≠ None` and `h n` still proves `f n ≠ None`.
The goal is ill-typed, and the user gets `E-MATCH-MOTIVE` with the note
"checking the type it would have: type mismatch" [measured]. The same
happens when the proof is inside a hypothesis's type (`big: (f n).get (h n)
> 3`) [measured], and `rewrite` has the twin error, `E-REWRITE-MOTIVE`
[measured]. Today's way round is to restate the lemma with the proof as a
parameter (`(some: f n ≠ None)`), which the `match` then copies; std's
`Option.get` and `InfiniteGraph.Search.toOption` are shaped so for this
reason (docs/syntax.md, SW-6871).

**The change.** When the usual motive fails to check, the `match` tries
again with each *proof argument* in the goal (and in the types it copies)
whose expected type mentions what the `match` replaces, taken out as a
fresh hidden variable of the replaced type. The helper the `match` becomes
gets one more parameter per such proof, and the call passes the original
proof (`h n`). This is the treatment variables in scope get today, extended
to proofs written in place. Only proofs, never data (§2.2). It is a new
rung on the retry ladder `bind_usual` already has, after the decision
transport (`carry.rs`), so nothing that checks today changes.

**What it should do.** `withTerm` above checks as written. Lemmas no longer
need to be restated over a proof parameter to be matched on, and proofs
like `aStarBoundedSpec` can match on `graph.aStar …` directly. Every term
it produces is checked by the kernel as before, so it can't accept a false
statement (§3). Nine `examples/reject` files that test `E-MATCH-MOTIVE`
through a proof argument would start to check and need new reproducers
(§8). Size: about 300 to 450 lines in `matching.rs` plus 150 for `rewrite`,
in two stages [estimated, §9].

## 1. Today

Probes, each a single file checked with `STITCHWORT_JOBS=2 nice -n 19
stitchwort check` [measured]:

| Probe | Result |
|---|---|
| `examples/reject/match-motive-proof-term.sw` (`withTerm` above) | `E-MATCH-MOTIVE`, "generalising this `match`'s scrutinee makes its type ill-formed", note "checking the type it would have: type mismatch"; `withVariable` in the same file checks |
| Same `h`, a hypothesis `(big: (f n).get (h n) > 3)`, goal `Unit`, `match returned: f n` | `E-MATCH-MOTIVE`, same message: the copy of `big` is ill-typed |
| Same goal as `withTerm`, `rewrite e` with `e: f n = Some m` | `E-REWRITE-MOTIVE`, "the checker says: type mismatch (expected `x' ≠ None`, but this has type `f n ≠ None`)" |

The mechanism [checked]: `generalised_read` (`crates/elab/src/matching.rs`)
reads the goal and every variable's type back to terms, finds the
scrutinees' normal forms in them (`normals`), and picks the variables to
copy (`copied`: types mentioning a scrutinee or an earlier copy, to a fixed
point). `bind_generalised` binds the scrutinees, the copies (in dependency
order) and the equations, and replaces occurrences with `Generalise::apply`.
`check_motive` then kernel-checks the helper's type (`motive_holds`), which
is where the error above comes from. `bind_usual` already retries a failed
motive twice, carrying a decision's `sound`/`complete` proofs along the
`match`'s equation (`Transport`, `carry.rs`, SW-2708).

## 2. The change

### 2.1 Which subterms

A **proof position** is an argument `t` of an application `head a₁ … aₙ`
(a function, a constructor, `J`, a record literal's field) where the
binder it fills has the proof mark `Proof` (`Term::Pi`'s `ProofMark`,
core.md "Proof marks"; constructors' fields are binders of the
constructor's type) [checked]. Its **expected type** is the binder's
domain with the earlier arguments substituted, *after* those arguments are
generalised: `T' = dom[a₁' … aₖ']`. It is read from the head's type, not
inferred from `t`, because many proofs (`byComputing`, a `Refl`) have no
type of their own, and because the type wanted is the position's, not the
proof's: in `match-bad-motive.sw`, `two (List.length [1, 1]) byComputing b`
needs `x = 2` at the proof's place once the length is `x`, while
`byComputing` itself proves `2 = 2`.

`t` is taken out when its generalised expected type `T'` differs from its
expected type before generalising (the same occurrence test the copies
use: `any_occurs` on a scrutinee's normal form, or a mention of a copy).
Outermost first: a proof position inside a proof that is taken out is gone
with it.

A proof under a binder of the goal (`∀ (k: Nat) => P ((f n).get (h' k n))`)
is taken out closed over the binders it mentions, `p: ∀ (k: Nat) => f' k
≠ None`, used as `p k`: a lambda lift of the proof, as `lift.rs` does for
whole proofs. A proof whose expected type mentions a variable the goal
binds *and* which can't be closed over it (a `Case` arm's pattern variable
in the goal's term) is left alone and the motive fails as today.

### 2.2 Proofs only, not data

The same step on data (`tag xs: Tagged (List.length xs)` in
`match-dependent-scrutinee.sw`) would also make the motive well-typed, but
it changes what the arm has to prove. A proof taken out loses nothing,
because any two proofs of one proposition are the same to the kernel
(core.md rule I) and nothing computes on a proof (rule F) [checked]: the
arm's goal with `p` is the goal with `h n`, refined. Data taken out
loses its identity: the arm must prove the goal for *every* `j: Tagged x`,
not for `tag xs`, which is often false. The `match` would succeed and leave
an unprovable arm, reported far from the cause. Lean generalises data with
a heterogeneous equation for this (`Lean.MVarId.generalize`'s `HEq` arm)
[cited]; that is a larger design with its own user-visible equations, and
SW-3714 already covers the main data case (one scrutinee mentioned in
another's type). Recommendation: proofs only (D-a).

### 2.3 Where the new variables bind

Each proof variable is bound after the scrutinees and before the copies,
joining the copies' dependency ordering (`dependency_order`): its type can
mention a scrutinee and earlier copies, and a copy's type can mention it
(the `big` hypothesis above, whose copy reads `(x.get p) > 3`). The same
proof met in the goal and in a copied type (equal terms) gets one variable.
The helper's parameter list becomes *base, scrutinees, proofs and copies
interleaved by dependency, equations*; the call passes `t` for each `p`
(`extra`, as `Term::Var` is passed for a copy). The variables are hidden
(`bind_hidden`), like the copies.

### 2.4 When it runs

Fourth on `bind_usual`'s ladder: the usual motive, then the two decision
transports, then this, each tried only when the one before fails with
`E-MATCH-MOTIVE` [checked: the ladder]. So every `match` that checks today
builds the same term and keeps its hash, and the extra read of head types
is paid only by a `match` that would otherwise fail. Running it first
instead would give the same arms (proof irrelevance) but different terms
and hashes for no benefit. The orchestrator's call; recorded here as the
recommendation.

The generalisation-as-written path (`as_written::first`, `bind_as_written`)
falls back to the usual path when its motive fails, so it reaches this rung
through the usual path; it needs no change of its own [checked:
`bind_as_written`'s doc, "Any error on this path but running out of
resources falls back"].

Two other paths bind a `match`'s scrutinees again and take the step the
same way, last: the retry with the hidden equation named
(`with_hidden_equation`'s rebinding, SW-6910), and a guard in a proof's
`match` (`refined_guard`, D3701), which never reports `E-MATCH-MOTIVE` but
splits unrefined when its goal can't be generalised. A guard takes the
proofs out only once that unrefined split has failed, so a guard that
checks unrefined keeps its term (SW-6912).

The decision transport may become a special case: a decision record built
in place, `{ holds = X, sound = S, complete = C }`, has `sound` and
`complete` in proof positions, which this step would take out. It doesn't
cover `d.sound a` with `d` not a record literal, so `carry.rs` stays for
now; folding the two together belongs to SW-1941 (one shared abstraction
module).

## 3. Soundness and well-typedness

**Sound.** The elaborator only proposes terms; the kernel checks the
helper (its type, then its body against it) and the call. The new helper is
`λ base, x, p⃗, copies, eqs. body` of type `Π base, (x: τ), (p⃗: T⃗'[x]),
copies, eqs. G'[x, p⃗]`, called as `helper base e t⃗ copies refl…`. If a
proof variable had the wrong type the kernel would refuse the helper or the
call: an elaboration error, never an accepted false statement.

**When it is well-typed.** The call's type is `G'[e, t⃗]`. Replacing
exactly the occurrences found and the proofs taken out, and nothing else,
gives back the goal `G` syntactically, so the call checks whenever the
helper does. The helper's type checks if every place that was ill-typed
after replacing the scrutinee was a proof position: each such place now
holds a variable of exactly the type it expects, and the rest of the typing
derivation is unchanged because no conversion it used could have depended
on which proof stood there (rule I compares proofs as equal, rule F never
computes with one; `J` on a proof computes by rule K from its ends, and a
match on a one-constructor proposition by rule S, neither looking at the
proof) [checked: core.md, "Proof irrelevance"]. It is **not** always
well-typed: it fails where the ill-typed place is data (§2.2), a conversion
needed the scrutinee's value (`v: Vec 2` used where `Vec (length [1, 1])`
is expected), a proof is bound by the goal and can't be closed over
(§2.1), or the occurrence test missed a copy hidden in a folded call (the
"unconfirmed" paths). Those keep today's error, improved (§6).

**Arms.** In an arm the proof variable has its type refined like any
copy: in `| Some v`, `p: Some v ≠ None`, and the goal is `Some ((Some
v).get p) = Some v`, which computes (`Option.get` never reads `p`).
`returned: f n = None` and `h` are still in scope, so `Void.impossible (h n
returned)` works unchanged in the `None` arm.

## 4. Indexed families and the copies

- **Dependent matching on an indexed family.** The proof variables are
  parameters after the scrutinees, so the helper's case tree refines their
  types along with the copies' when it solves an index. They are
  propositions, so index unification never takes one apart and never finds
  a conflict in one: an equation between proofs is deleted (core.md, index
  unification, "Deletion") [checked]. No new `E-INDEX-STUCK` can come from
  them.
- **Copies.** A copied hypothesis's type goes through the same step as the
  goal, sharing variables with it (§2.3). The copies' fixed point (a type
  mentioning a copy is copied) counts a proof variable as a copy, so a
  variable whose type mentions only a taken-out proof is copied too.
- **Equations.** A named equation `returned: f n = x` is bound after the
  copies and is about the original expression; unaffected.
- **`cases`** goes through the same `bind_usual` with `skip` set, where
  the decision transport is tried on its own branch of the ladder; the new
  rung belongs on both branches [checked: `bind_usual`].
- **`f.unfold` and function equations** show the helper's call, which now
  has proof arguments; they should print as the proofs written (`h n`)
  [estimated; the lane checks one].

## 5. Other systems

- **Lean 4 `match`** abstracts each discriminant from the expected type
  with `kabstract` and, by default, also generalises *local variables*
  whose types depend on discriminants that are free variables
  (`generalizing`, default true for that step; it is abandoned silently if
  the new motive is "type incorrect") [cited: `Lean/Elab/Match.lean`,
  `generalize`, lines 868-918; reference manual, "Generalization"]. Proof
  subterms of the goal are not generalised: an ill-typed motive is a type
  error, and the manual's `boolCases` example shows the resulting
  "application type mismatch" [cited]. `match h : e with` adds the
  equation `h : e = p` in the arm [cited], which Stitchwort has as `match
  h: e`. A motive can be given by hand with `(motive := …)` [cited].
- **Lean's `generalize` tactic** abstracts a term and fails with "result is
  not type correct", or, given an equation name, generalises with `HEq`
  [cited: `Lean/Meta/Tactic/Generalize.lean`].
- **Batteries' `generalize_proofs`** is the manual form of this proposal:
  it "generalize[s] any proofs occurring in the goal or in chosen
  hypotheses, replacing them by local hypotheses", noted as "useful to
  eliminate proof terms to handle issues with dependent types", and goes
  into the types of the proofs it generalises up to `maxDepth` (8) [cited:
  `Batteries/Tactic/GeneralizeProofs.lean`].
- **Agda's `with`** generalises "all occurrences of the term in the goal
  type and argument types"; "generalisation does not always produce
  well-typed results", and the error shows the with-function's type, which
  the docs suggest copying out and checking separately [cited: Agda docs,
  "With-Abstraction", "Generalisation" and "Ill-typed with-abstractions"].
  Simultaneous abstraction, `with f n | h n`, generalises later terms'
  types over earlier ones, so an Agda user abstracts the proof by hand
  [cited, "Simultaneous abstraction"].

So none of the systems cited does this automatically in its `match`;
Batteries and Agda's simultaneous `with` offer it as a manual step.
Stitchwort can do it automatically without changing what an arm proves
because its kernel compares proofs irrelevantly (§3).

## 6. When it still fails

Today's message gives no place: "checking the type it would have: type
mismatch" [measured]. With proofs handled, what's left is data or a value
a conversion needed, so the message should point at it:

```
[E-MATCH-MOTIVE] Error: generalising this `match`'s scrutinee makes its type ill-formed
  ╭─[ … ]
  │   tag xs
  │   ─┬────
  │    ╰── this has type `Tagged (List.length xs)`, and would need `Tagged x`
  │ Note: proofs written in the goal are taken out as variables, but this is data:
  │       what the arm proves would no longer be about `tag xs`. Match on both
  │       (a helper with `(n: Nat) (t: Tagged n)` parameters), or state the
  │       lemma with it as a parameter.
```

That is: the first ill-typed place's span (the kernel error's term mapped
back through the read-back, as `rewrite`'s note already does for its
expected and actual types), whether it is data or a proof that couldn't be
taken out (and why: bound in the goal), and the existing helper note. The
text is user-visible wording, which the orchestrator settles in review.

## 7. `rewrite`

`rewrite e` builds its motive the same way, and fails on the same goal
[measured]. The step applies unchanged: a `J` motive `y _ => G'[y, p⃗]`
can't take extra parameters, so the proofs are taken out as `let`s of the
rewritten goal's terms, or, more simply, transported along the rule as
`carry.rs` does for decisions (`J (y _ => T'[y]) t rule`); with proof
irrelevance the result is the same goal. `rewrite.rs` already has the
carry hook, so this is the smaller of the two. Recommended as stage 2
(D-b).

## 8. What could go, and what changes

**Helpers and restatements.** A grep for helpers that exist only to take
a proof as a variable (`E-MATCH-MOTIVE` in comments, "proof as a
parameter", SW-6868 and SW-6871 commits) finds:

- `Option.get` and `InfiniteGraph.Search.toOption`: these are real API
  (a function needs its proof somewhere), so they stay; only their doc
  in syntax.md, which says they take proofs "for this reason", changes.
- `InfiniteGraph.Search.toOptionSome`, `toOptionNone` and
  `foundOrUnreachable` are lemmas over a variable `search` that
  `aStarBoundedSpec` (std/InfiniteGraph/AStar.sw, around line 1380) calls
  with `graph.aStar …` and a `never` proof instead of matching on the
  search. They are useful API too; `aStarBoundedSpec`'s proof could match
  directly, which is a readability call for the implementing lane.
- The syntax.md paragraph at "The last one meets a proof written in the
  goal" (around line 3463) becomes a description of the step.

Decision-shaped failures (SW-2833's `Fin.ofNatCheckDec`, SW-4390's guards,
`examples/reject/match-if-decision-getlt.sw`) involve a proof bound by a
branch *inside* the goal (`h => xs.getLt position h`), which this step
leaves alone (§2.1). Not expected to change; the implementing lane probes
them once.

**Reject examples that would flip.** These use a proof argument
(`byComputing` passed to a function taking `m = 1` or `m = 2`) as the thing
that goes ill-typed [checked by reading; that they flip is inferred, not
run]: `match-bad-motive`,
`match-motive-field-annotated`, `match-motive-field-later`,
`match-motive-hypothesis-annotated`, `match-motive-hypothesis-later`,
`match-motive-param-annotated`, `match-motive-param-later`,
`match-motive-goal-later`, and `match-motive-proof-term` itself. Most exist
to test the waiting machinery of D2090 (the motive checked once an unknown
is solved), not the proof. The lane moves each to `examples/accept` and
writes a reject twin with a *data* argument in the same place (a `Tagged`
index), so the waiting paths keep a test that fails.

## 9. Size and stages [estimated]

- **Stage 1, `match` and `cases`:** proof positions found by walking the
  read-back goal and copied types with the head's type at hand (the
  elaborator's inference on the read-back term, in the `match`'s context);
  binding and passing them; the fourth rung; the improved message (§6);
  the closure form for proofs under goal binders. About 300-450 lines in
  `matching.rs` (most of it the walk), 5-8 example files, the reject
  twins, syntax.md and the guide's match section. Opus, as a core
  elaborator change (D2506); one lane.
- **Stage 2, `rewrite`:** the transport form in `rewrite.rs`, about 150
  lines and 3-4 examples. Sonnet could do it from stage 1's code.

No kernel change, so `docs/core.md` is untouched. The self-hosted formatter
is unaffected (no syntax). Terms change only for programs that fail today,
so no existing hash moves.

## 10. Decisions

- **D-a:** Should a `match` take out only proofs written in the goal, and
  keep `E-MATCH-MOTIVE` (with a message naming the place, §6) when what
  goes ill-typed is data? [rec: yes, proofs only. A proof taken out loses
  nothing; data taken out would leave arms that are often unprovable, far
  from the cause. Data has its own ticket, SW-3714.]
- **D-b:** Should `rewrite` get the same step (stage 2, after `match`)?
  [rec: yes. The same goals fail the same way today, and users meet both.]

The rest is the orchestrator's: running the step only after the usual
motive fails (§2.4), the closure form (§2.1), the wording of §6, and
whether `aStarBoundedSpec` is simplified.

## 11. Sources

Fetched 13 Dec 2026:

- Lean 4 source, `src/Lean/Elab/Match.lean` (master at `345a0dfb0`):
  `generalize`, `elabDiscrs` (`kabstract`). <https://github.com/leanprover/lean4/blob/master/src/Lean/Elab/Match.lean>
- Lean 4 source, `src/Lean/Meta/Tactic/Generalize.lean`: "result is not
  type correct", the `HEq` arm. <https://github.com/leanprover/lean4/blob/master/src/Lean/Meta/Tactic/Generalize.lean>
- Lean Language Reference, "Pattern Matching" (generalisation,
  `generalizing`, `motive :=`, `h : e`). <https://lean-lang.org/doc/reference/latest/Terms/Pattern-Matching/>
- Batteries, `Batteries/Tactic/GeneralizeProofs.lean` (module doc,
  `maxDepth`). <https://github.com/leanprover-community/batteries/blob/main/Batteries/Tactic/GeneralizeProofs.lean>
- Agda documentation, "With-Abstraction" (Generalisation, Simultaneous
  abstraction, Ill-typed with-abstractions). <https://agda.readthedocs.io/en/latest/language/with-abstraction.html>

In the repo: `crates/elab/src/matching.rs` (`generalised_read`,
`bind_generalised`, `bind_usual`, `check_motive`, `motive_holds`,
`Generalise`), `crates/elab/src/carry.rs`, `crates/core/src/term.rs`
(`ProofMark`), `docs/core.md` (proof marks, proof irrelevance rules I, F,
K, S; index unification), `docs/syntax.md` (around line 3463).
