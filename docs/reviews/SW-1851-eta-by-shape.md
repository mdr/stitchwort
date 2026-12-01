# SW-1851: review of eta by shape (record eta stage 3)

Fable, 1 December 2026. Reviewed `git diff main...lane/SW-1851` (commits
7f55b9aad, 4d8156d9c, acf7c7e93) by reading the code and docs, and by small
probes with the lane's release binary. No builds or test suites were run.

**Verdict: merge.** No soundness problem found, conversion still ends, the
kernel spec matches the code, no theorem statement changed and nothing
accepts less. Four optional follow-ups are listed at the end; none blocks
the merge.

## 1. Soundness

The whole kernel change is one deleted line: `qualifies_for_eta`
(`crates/core/src/check.rs:3617-3634`) no longer reads `data.record`. What
is left is: final, exactly one constructor, not `no_eta`, no indices, not
in `Prop`, a group of one, at least one field whose sort isn't `Prop`, and
no field type mentioning the type (as `Data`, `Ctor` or `Proj`). The two
rules themselves (`value.rs:3377-3401` rule 2, `value.rs:6299-6326` rule 1)
are unchanged, as is the typing of `Proj` (`check.rs:1237-1281`), which
still needs the scrutinee's inferred type to be `D` itself.

The record flag was never part of the soundness argument: the argument at
`check.rs:3575-3615` is about the shape, and a type declared with `|` that
has the shape is the same kernel object as a record with the flag off. So
the question is only whether some type now admitted lacks a property the
argument relied on and records happened to have. I looked for one in each
direction the brief names and found none.

| Candidate | Why it's not admitted, or is safe | Evidence |
|---|---|---|
| One-constructor family with indices | `data.indices.is_empty()` | `check.rs:3625`; probe: `type Tag (a: Nat): Nat → Type = \| MkTag (u: Nat): Tag a a`, a `match` on `x: Tag 0 1` stays stuck (`E-REFL`) |
| A type in `Prop` | `data.sort != Sort::Prop`; a data field can't be read out of it | `check.rs:3626`; probe: `x.n` on `type P: Prop = \| MkP (n: Nat)` is `E-UNKNOWN-FIELD` |
| A proposition passed as a `Type` parameter (`Pair (1 = 1) Nat`), so that a field in `Type` holds a proof | universes are exact | probe: `E-UNIVERSE`, "expected something of type `Type`, but this has type `Prop`" |
| Only proof fields | `field_sorts.iter().any(\|s\| *s != Sort::Prop)` | `check.rs:3628`; probes: `MkM (ok: 1 = 1) (ok2: 2 = 2)` doesn't compute on an unknown, and `x = y` fails |
| The only data field has a unit-like or all-proof type (`MkW (u: Unit)`, `MkW2 (c: Checked)`) | has eta, and is safe: `x.u` and `y.u` are two different neutrals, and neither `Unit` (no fields) nor `Checked` (all proofs) has eta, so no chain `x ≡ C x.u ≡ C y.u ≡ y` exists | probes: `∀ (x y: W): x = y` and the `W2` form both `E-REFL` |
| Data field beside a proof field (`MkSmall (n: Nat) (ok: n ≤ 5)`) | `s = MkSmall s.n h` holds for any `h` (rule I on the proof field); `s = t` from `s.n = t.n` doesn't hold by computing | probe |
| Mutual pair | `data.group.len() == 1` | `check.rs:3627`; probe: `x = MkB x.a` fails for a two-type group |
| Recursive, directly, nested, or under an arrow | no field type may mention the type | `check.rs:3629-3633`; `examples/reject/eta-by-shape-recursive.sw` (`rest: Nat → Stream`) |
| Recursion hidden behind a definition or a later type | a field type can only refer to final declarations, and nothing final can mention a pending type | `check.rs:3654-3660` (group declaration) |
| A large field (`MkDyn (a: Type) (x: a)`) | refused in `Type` (`E-UNIVERSE`); in `Type 1` it has eta, which is sigma eta and sound: `d = MkDyn d.a d.x` holds, `d = e` doesn't | probes |
| A value of the type that isn't a constructor (compact forms) | the only compact values are `Nat`, `NatAdd` and `Chars` (`value.rs:36-43`): numbers and `List Char`, both two-constructor types. A `Char` is `Ctor(Char, 0, [code, valid])` and a `Text` is `Ctor(Text, 0, [chars])`, so `project` (`value.rs:3969-3983`) never meets a compact form at an eta type | probes: `'a'.code = 97`, `"ab".chars = ['a', 'b']`, `MkText t.chars = t`, all by `byComputing`; `t = ""` refused with a counterexample |
| Effect types: `Abort`, `Fail`, `Emit`, `Effect.SigMap`, `Effect.Rec` | ordinary data: an ability's type has one constructor per operation (`Fail` is `stop (msg: Text)`), `SigMap` is two function fields (`std/core/Effect.sw:47-48`), `Rec` is `Recur (x: req)` (`Effect.sw:269`). None has indices or a special value form. Rule 2 is off while a program runs (`value.rs:4023-4025`), so handlers and the runtime see no change | reading |
| Interface dictionaries, now that the record condition is gone | still marked `no_eta` from the declaration (`elab/src/lib.rs:2893-2900`), tested in `!data.no_eta` | `check.rs:3624` |
| Same layout, another type (`Pair` and `Span`) | `infer_proj` refuses `Proj(Span, 0, p)` for `p: Pair`; in conversion, rule 1 on `MkSpan p.fst p.snd` against `p` compares `p.Proj(Pair, 0)` with `p.Proj(Span, 0)`, and projections compare by type and index | `check.rs:1262-1272`, `value.rs:6530`, `reference.rs:1694` |

Three more things I checked because they are where eta has gone wrong in
other systems:

- **Termination checking.** A projection gives no evidence of descent
  (docs/core.md "Elsewhere"). Probe: `depth (Node w) = Succ (depth
  w.inner)` with `w: Wrap Tree` is `E-TERMINATION`. So eta on `Pair` and
  `Wrap` opens no new recursion.
- **The check cache.** The flag isn't hashed, but an entry is a hit only
  for the kernel build that wrote it (`cache/mod.rs:146-158`), so an entry
  checked with eta never reaches a kernel without it.
- **The back ends.** Running and extraction don't depend on the flag:
  `Term::Proj` compiles as the match it means in the runtime
  (`rt/src/lower.rs:843-846`) and as field access by the type's own key in
  JS (`js/src/expr.rs:175-192`). Probes: a program reading `.fst`, `.code`,
  `.chars`, `.inner` and a pattern lambda over pairs runs natively with the
  right output, and the same functions extracted with `build --js` return
  the right values under node.

I tried to build a closed proof of `False` or of `p = q` for two unknowns
through each row above and got none: every attempt was refused for the
reason the table gives.

## 2. Conversion and the unifier

- **Rule 1 ends** without appeal to the type: one side is a constructor
  value, and each pair it pushes is a field of that constructor against a
  projection (`value.rs:6316-6324`). The constructor side strictly shrinks.
  Two neutrals are still compared structurally (`value.rs:6530`), so rule 1
  is never reached with nothing to consume.
- **Rule 2 ends:** it removes a `case` and adds none
  (`value.rs:3397-3401`). The type isn't recursive, so no definition can
  recurse structurally on a value of it without first matching a
  constructor of a recursive type, which has no eta.
- **Nested pairs:** `unassocAssoc` in `examples/accept/eta-by-shape.sw`
  checks; the cost is the type's nesting, fixed by the declaration.
- **Unknowns.** The unifier's rule 1 (`unify.rs:2293-2317`) fires only for
  a constructor against a neutral that isn't blocked on an unsolved
  unknown; an unknown itself is taken by the solving arms above it, with
  the occurs check. It never expands `?m` into a constructor of new
  unknowns, the step that looped in Agda. Probes: `?p.fst = 3` with `?p`
  otherwise free reports "not worked out"; `?p` against `(?p.fst, q.snd)`
  reports the two as unequal. Both return at once.
- **Blow-up:** none found by reading. The lane's measurements (whole AoC
  -0.4%, roguelike +4.2%, worst namespace 1.20x) are within the plan's
  limits (5% for AoC, 2x for a namespace). The plan sets no limit for the
  roguelike; +4.2% is under the 5% it allows AoC.

One consequence worth knowing, not a fault: `?m` against `(?m.fst,
?m.snd)` is true for every `?m` by eta, and the unifier answers
"different" by the occurs check. It was refused before eta too, so nothing
regresses.

## 3. The kernel spec

`docs/core.md` "Record eta" states what the code does. The five conditions
(lines 322-326) are the conjuncts of `qualifies_for_eta` one for one, with
"final" in the sentence above them; the sixth is gone with a sentence
saying what it was. The Records paragraph (line 109) now says checking
doesn't depend on the flag, which is true: the remaining readers of
`data.record` in `crates/core` are `float.rs:564`, `determined.rs:65`,
`js_repr.rs`, `hash.rs:717` and the one-constructor check at
`check.rs:3963`, none of which decides a typing or conversion question for
a non-record. `Proj`'s typing (lines 46, 83) and rules 1 and 2 (341-351)
needed no change and are still right.

Two small inaccuracies, neither introduced by this lane:

- The list of held natives in rule 2's paragraph (line 351) and in
  `value.rs:4040-4042` omits `Float.sqrt`, which
  `the_float_operations_on_records_are_held` pins
  (`eta_hold.rs:95-106`).
- Rule 2's paragraph still says "on an unknown record"; with stage 3 it's
  any type with eta. Wording only.

## 4. Statements, and whether anything accepts less

- **No statement changed.** Every hunk under `aoc/` and `tools/fmt/` is
  inside a proof body: nine deleted `match` arms in eight AoC files, five
  deleted arms in `Syntax/DeafProofs.sw`, and one call in
  `Syntax/FollowsBase.sw:559-560` given `[self := self] [selfTwin :=
  selfTwin]`. No `theorem` or `def` header line is touched.
- **No driver, grammar check or acceptance theorem is touched**, and
  `tools/fmt/src/Fmt/Tests/MustAccept1.sw` isn't in the diff. Nothing in a
  proved tool accepts less (D3688).
- **The deleted arms are warnings, not new refusals.** Probe, the shape of
  `checkGridOk`: on `main` the arm `| Some (index, _) => (Result.errNotOk
  h).impossible` is required (`E-NONEXHAUSTIVE` without it). On the lane it
  is `W-UNREACHABLE`, "here `h` is `Err … = Ok ys`, which can't hold ...
  the arm can be deleted", and the file still checks with the arm kept.
  The pair pattern no longer has to be split before `h` computes, so the
  coverage check sees the contradiction itself. A program that keeps such
  an arm is still accepted.
- **Checked:** `Aoc.Year2021.Day13.Proofs` (one edited day) checks with the
  lane binary.
- **One inference change**, which is the reason for the `FollowsBase.sw`
  edit: `listItemsEnd ?self inner open pair` used to stay stuck on the
  unknown `pair`, so comparing it with the goal's call fixed `?self`. It
  now computes through the pair, the call is gone from both sides, and
  `?self` is no longer found. This is the cost every system with eta pays
  for an implicit that appears only in a call eta opens. One site in
  `tools/fmt`; the fix is to name the implicit. It's a program that
  elaborated before and needs an annotation now, so it is user-visible, but
  it isn't a narrowing of a proved tool.

## 5. Tests

Each item of the plan's must-reject list (record-eta-remaining.md §2,
stage 3):

| Must reject | Where | Live? |
|---|---|---|
| `(p q: (Nat, Bool)) → p = q` | `reject/eta-by-shape-two-unknowns.sw` | Yes: `E-REFL`, with a counterexample |
| `p = (p.snd, p.fst)` | `reject/eta-by-shape-swapped.sw` | Yes: `E-REFL`, with a counterexample |
| `Pair` against `Span` | `reject/eta-by-shape-other-type.sw`; `a_projection_of_another_type_by_shape_is_refused` (`record_eta.rs:533-557`) | Partly. The kernel test's first assertion (`Proj(Span, 0, p)` is `E-TYPE-MISMATCH`) is the plan's case and is live. The example, and the test's second assertion (`pairIsSpan`), fail when the equation's two sides are typed, before conversion is asked anything, so they don't exercise rule 1 across types |
| A recursive one-constructor type | `reject/eta-by-shape-recursive.sw` | Yes for the stated reason (`s` and `More s.head s.rest` aren't equal). It can't be shown to pass with the condition off without a kernel switch; `a_recursive_type_has_no_eta` (`record_eta.rs:281-301`) pins the flag |
| Only a proof field | `reject/eta-by-shape-proof-only.sw` | Yes, same remark; `a_record_of_proofs_only_has_no_eta` (`record_eta.rs:233-268`) |
| An interface dictionary | `an_interface_dictionary_has_no_eta_and_hashes_apart` (`record_eta.rs:451`), `check_cache.rs:423-437` (`dictEta`, cold and warm) | Yes, existing tests; the lane reran the cache one |
| `?m` against `(?m.fst, x)` | `an_unknown_against_a_pair_of_its_own_field_is_circular` (`unify.rs:5613-5637`) | Yes: fails from both sides and leaves `?m` unsolved |

Nothing on the list is missing. Two gaps in how directly they're tested:

- The core tests for the negative conditions (recursive, proofs only, no
  fields, mutual, proposition) all declare their types with the `record`
  helper. The flag is no longer read, so they do cover the code path, but
  no core test declares a recursive or proof-only type with `data(...)`.
  `eta_is_decided_from_the_declaration` (`record_eta.rs:80-85`) has the
  only by-shape assertion, a positive one.
- No test calls `conv` on `MkSpan p.fst p.snd` against `p: Pair`. By
  reading it answers "different" (section 1, last table row), in both
  evaluators.

The must-accept list is covered by `examples/accept/eta-by-shape.sw`; the
`'L'` pattern case is the existing `literal-match-facts.sw`, which the lane
reran.

## Follow-ups (optional, none blocks the merge)

1. Add a `conv` assertion to
   `a_projection_of_another_type_by_shape_is_refused`: the `Span`
   constructor of a pair's projections against the pair is "different", in
   the machine and the reference evaluator. A few lines.
2. Give `a_recursive_type_has_no_eta` and
   `a_record_of_proofs_only_has_no_eta` a `data(...)` case each.
3. docs/core.md and `value.rs:4040`: add `Float.sqrt` to the held natives;
   say "a value of a type with eta" for "record" in rule 2's paragraph.
4. Commit 7f55b9aad deletes the AoC arms before 4d8156d9c gives the kernel
   eta, so at that commit the eight files are `E-NONEXHAUSTIVE`. Harmless
   once merged, but a bisect landing there fails for an unrelated reason.

## Findings worth a ticket

- **An implicit fixed only by a call that eta opens is no longer found**
  (section 4, `followsListItemsEnd`). The unifier could try the two calls'
  arguments before opening them when both sides were written as calls of
  one definition and one has unsolved unknowns. One site today.
- **The "stuck on `t`" note misleads for a type with eta.** For `∀ (t u:
  Text): (t ++ u).length = t.length + u.length := byComputing` the error
  says "the left side is stuck on `t` ... a `match` on `t` (or `cases t`)
  splits it". With eta a `match` on `t` changes nothing: it is stuck on
  `t.chars`, a list.

## Working friction

- The brief's diff command and file list were enough; no time lost there.
- `stitchwort check` wants a namespace, and
  `src/Aoc/Year2021/Day13/Proofs/Parse.sw` declares `Aoc.Year2021.Day13.Proofs`,
  not `…Proofs.Parse`. One wasted call, under a minute; the error message
  named the right namespace, which was all the help needed.
- The brief says "no builds, no test suites" and also asks whether each
  must-reject is live. Liveness in the plan's sense (fails with the rule
  off) needs a kernel switch and a build, so for the recursive and
  proof-only cases I could only confirm the failure's stated reason. A line
  in the brief saying which of the two was wanted would have saved a few
  minutes of deciding.
