# Hint ticket triage, 17 Dec 2026 (main at 414475dde)

Probes: `/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/hint-triage/p1/src/*.sw` (single files, `lint FILE`) and `p2/` (a project, for `lint --fix --dry-run`). All lint code is in `crates/elab/src/lint.rs` (6600 lines) unless named. "Matt?" = wording or whether a hint exists.

| Ticket | Still applies? | Files | Matt? | Model | Size | Clashes |
|---|---|---|---|---|---|---|
| SW-5229 symmetric ops | Yes (probe) | lint.rs `named_arguments` (4226), docs/codes/L-NAMED-ARGUMENTS.md, docs/syntax.md; with an attribute: attribute table + std Nat ops | Yes: attribute vs name rule | Sonnet after the call | S (rule) / M (attribute) | lint.rs; 6840 (same file, other fns) |
| SW-5076 conjunction-record 4+ | Mostly moot; small residual | lint.rs `take_apart` (3986), `take_apart_depth` (3971) | No | DeepSeek, or close | XS | lint.rs |
| SW-5344 match-some vs `f.eqN` by name | Yes, narrowed to definitions written as arms; guide allow now unused | lint.rs `definition_alts_kind` (1125), `clause_lambda_kind` (1054), lint_match_some.rs, driver fixes; docs/guide/examples/proofs.sw:544 | No (wording at most) | Opus (needs a unit-wide fact + cache design) | M-L | lint.rs; 6821 (same area, lint_let_else) |
| SW-5829 container_kind unknown | Blocked, not probeable | crates/elab/src/membership.rs `container_kind` (280), queue.rs, lint.rs L-MEMBERSHIP narrowing | No (design agreed in docs/proposals/membership-open-result.md) | Opus | M | Needs SW-5825 first (backlog) |
| SW-5882 check hides L-SHADOW | Premise moot; residual is policy | crates/driver check summary ("N lint hints, not shown"), level table in lint.rs | Yes: show hints on check? | Sonnet if yes | XS | none |
| SW-6517 unused-ability nested lambda | Yes (probe) | lint_unused_ability.rs, check.rs (`Ctx`, `SavedContext` 363, `save_sharing` 776), effects.rs `note_passed` (1481), lint.rs `note_lint_performed` (1645) | No | Opus (touches the checker's ability record and sharing identity) | M (1-2 h per ticket) | check.rs/effects.rs lanes |
| SW-5959 guard-repeat widen | Yes (probe) | lint_guard_repeat.rs (330 lines), its fix in driver/fixes.rs, docs/codes/L-GUARD-REPEAT.md | Mild: `b = a` bound-first case (fire without fix?) | Sonnet | S-M | lint_guard_repeat.rs only |
| SW-6821 let-else other shapes | Yes (probe, doc says so) | lint_let_else.rs (95 lines), lint.rs 859/6483; option 2 touches lowering in crates/syntax/src/lower/ | Yes if it becomes "a hint with no fix" (new wording, silent-by-design today); no if lowering | Sonnet for hint-only; Opus for lowering | S / M-L | lint_match_some.rs lane (same lines for eq names) |
| SW-6840 L-RANGE rangeFrom | Yes (probe) | lint.rs `range_from_call` (1921), `range_args` (5917), `range_diagnostic` (5934), the `ranged` branch (3630); then sweep Sort.sw:12, Split.sw:257/341, AoC sites | No (decided in allow audit) | Sonnet for the lint; sweep Sonnet, with statement restating checked by the orchestrator (D2436) | M (lint S, sweep M) | std List/Split.sw proofs; lint.rs |
| SW-6591 sum-by Set/Map | Partly done; residual real | lint.rs `sum_by` (3159), `sum_by_diagnostic` (6299), dot.rs `note_dot`, goals lint_facts | No | Opus-or-Sonnet: Sonnet (facts plumbing, existing pattern) | M | lint.rs; dot.rs |
| SW-6830 chain fixes | Done by SW-6846; cannot reproduce | none | No | none: close, or one verification | XS | none |

## SW-5229 (L-NAMED-ARGUMENTS on symmetric ops)

Applies. `def xor3: Nat := Nat.xor 29 7`, `Nat.max 29 7`, `Nat.gcd 12 18` each give `[L-NAMED-ARGUMENTS] Hint: this call passes 2 literals by position`. A test can't carry `@[allow "named-arguments"]` (docs/syntax.md says so for tests; `@[allow …]` on a `test` doesn't parse as an attribute list in my probe either, though my probe used the wrong attribute syntax first, so treat that as the docs' word).

Code: `Elaborator::named_arguments`, lint.rs:4226. It skips builders, theorems, and table rows (SW-6839); `usable_name` (4343) only filters unusable names.

Decision: Matt's (the ticket says so): which calls the hint leaves alone. Options: (a) an attribute on the callee (`@[symmetric]`: new user-visible attribute, std to mark), (b) a rule on parameters of one type named like `m n` / `a b` / `x y` (cheap, may over- or under-reach), (c) the SW-5223 triage's view (docs/reviews/SW-5223-hint-triage.md, T2: "a conventional operation reads fine"): skip calls of library operations whose name is the meaning (`Nat.xor`, `Nat.shiftRight`). My lean is (b) restricted to two parameters of the same type with single-letter names, with no new attribute; it fits the table-rows precedent. One D question.

Size S after the answer. Sonnet.

## SW-5076 (conjunction-record only 4+)

Mostly moot. The statement lint already needs 4+ conjuncts (`conjuncts(e) >= 4`, lint.rs:4160). The take-apart lint fires at depth 3, and a right-nested chain 3 fields deep needs at least 4 conjuncts anyway: probe `theorem use3 … (h: A ∧ B ∧ C): … := h.right.right` gives nothing (depth 2), `.right.right.left` on a 4-conjunct hypothesis fires. The residual is that `take_apart` is syntactic: any `.left/.right` chain of depth 3 in a theorem fires, so a record with fields named `left`/`right` does (probe: `p.right.right.right.left` on nested `{ left, right }` records in a theorem gives `[L-CONJUNCTION-RECORD]` and its note says "Note 2: `p` has the type `P0`: that is the definition to make a proposition record"). Real but very rare. The fix: require the chain's head to have a conjunction type (needs a type fact) or the field to resolve to `And.left/right`. Probably close as moot, or XS DeepSeek task.

## SW-5344 (match-some vs equations by name)

Partly changed since filing. A whole-body `match x with` in a definition no longer fires (SW-7042 and SW-6813 whole-body rules), so `docs/guide/examples/proofs.sw:544` `@[allow "match-some"]` on `keyword` is now unused: `lint docs/guide/examples/proofs.sw` shows `[L-ALLOW-UNUSED] Hint: match-some doesn't fire here`. That allow can be dropped now (one-line, fixup; the guide comment above it "Written as arms: the proofs below use its equations" stays true).

Still applies for a definition written as arms, with its equation used by name:

```
def kw3: Nat -> Option Nat
  | 0 => Some 1
  | 1 => Some 2
  | _ => None
theorem kw3Zero: kw3 0 = Some 1 := kw3.eq1
```
fires `[L-MATCH-SOME] Warning: this definition's arms only match: write `:= match some |``. Code: `clause_lambda_kind`/`definition_alts_kind` (lint.rs 1054, 1125, called at 1515). The check there ("used elsewhere") looks only at parameters, not at `f.eqN` uses. As SW-5258 said, lints run per declaration and the check cache keeps per-declaration results, so "used by name elsewhere" is a unit-wide fact. Options: (a) a fix-time check only (the fix trial already re-checks the whole unit: the trial would refuse because `kw3.eq1` no longer exists; so the *fix* is already safe, only the hint is misleading); (b) record per declaration the `.eqN` names it uses, and make the hint a function of that, which needs a cache dependency edge. Tell: (a) is free, since the trial refuses; check by running `lint --fix=match-some --dry-run` on the probe (not done). Needs design: Opus for (b). Hint wording not Matt's.

## SW-5829 (container_kind)

Not probed: it depends on SW-5825 (queue item that lets ∈ wait on an open expected type, backlog) and its stage tickets 5826/5827. The code is `container_kind` in crates/elab/src/membership.rs:280: an `infer` error returns `Container::List` ("Its own error is reported when it's elaborated as part of the proposition"), and an unknown (meta) type is treated as a list (the `unknown` flag). Opus/Fable, 40 min after stage 1. Not a candidate for today unless SW-5825 is started.

## SW-5882 (check hides L-SHADOW)

The premise is moot. The note's case, a pattern hiding its own earlier binding (`| (a, a) => a`), is no longer a shadow: repeated names compare (the lowering is the guard), and it reports `E-NONEXHAUSTIVE ... this arm repeats `a`, which compares` (probe F.sw). SW-5880 (error for repeats) is still backlog and not needed. What remains is a policy question: `check` says `2 lint hints, not shown` for `| Some x => x` hiding a parameter `x` and for `let x := x + 1` (probe E.sw: `lint` shows both as `[L-SHADOW] Hint`). Whether `check` shows hints (or this one) is Matt's, since it changes every user's output. Recommend: close the ticket, no change. If he wants it: XS Sonnet, the check summary in crates/driver and the snapshots that print `lint hints, not shown`.

## SW-6517 (unused-ability, nested lambda)

Applies. Probe G.sw: `def f (n: Nat): {Fail} (Nat → {Fail} Nat) := x => Fail.fail "no"` gives no hint, while `def f2 (n: Nat): {Fail} (Nat → Nat) := x => x` and `def f3 (n: Nat): {Fail} Nat := n` give `[L-UNUSED-ABILITY] Hint: Fail is declared but never performed`. The plan on the ticket (SW-6516 lane) is `fn_depth` and `in_comp` in `SavedContext`, `Performed` gains a depth, `note_passed` adds 1 per function type inside a computation. It touches the ability checker and `save_sharing` identity, so Opus; the ticket says 1-2 h. Low impact (hides a hint only); tests: lints.rs. Local defs with the same row stay unfixed.

## SW-5959 (guard-repeat widen)

Applies. Probe H.sw: `| (a, b) if a = b => 1` fires; `| (a, b) if a = b => a + b` (b used in the body) is quiet; `| (a, b) if b = a => 1` is quiet (doc says deliberately, since the equation would turn round). Code: lint_guard_repeat.rs (the module doc lists the silent cases; "a `b` the rest of the guard or the body still uses" is the one to widen, via `Shape`, `free_names_of`), fix in crates/driver (`fixes.rs`). Needs scope checking when renaming `b` to `a`: shadowing by inner binders, or-patterns. Small judgement call on `b = a` (fire without a fix, or a convertible fix): implementation, mine to settle. Low value (hint fires nowhere in the repo). Sonnet, 30-45 min.

## SW-6821 (let-else other shapes)

Applies by design. docs/codes/L-LET-ELSE.md: "It stays silent where the way out is written as a constructor (`None`, `Err _`) or comes first." Probe I.sw: `| _ => None` fires, `| None => None` doesn't. Code: `let_else_match` in lint_let_else.rs:46 (`matches!(out.patterns[0], Pattern::Wildcard(_))`). Options on the ticket: (1) a hint with no fix saying the equations change (new hint wording, and it would fire on std/aoc/rogue/tools widely: expect a sweep and `@[allow]`s, which is SW-6810's equations rule in tension, so I'd advise against: a hint that fires and can't be acted on without changing equations is noise); (2) lower `let p := e else x` to the written constructor when the pattern's type has two constructors, so the term stays the same: a lowering change in crates/syntax/src/lower/ and elaborator, which changes what `let else` means for equations, and the formatter parity rule (tools/fmt reads the same syntax, so if the surface syntax doesn't change, no fmt work, but a proof-tool slice that mentions `let … else` lowering would). Option 2 is core-language adjacent: Opus. Matt's call on (1) existing at all (a hint with no fix); the lowering is implementation, but needs a design look first.

## SW-6840 (L-RANGE rangeFrom)

Applies. Probe J.sw: `List.rangeFrom (b - a) a` gets no hint (SW-6833 made it quiet: lint.rs:3632 sets `ranged = true`, `range_args` excludes it). The convertibility argument in docs/reviews/allow-audit-2026-12-13.md T8 (`List.range a b` is `List.rangeFrom (b - a) a` by delta) is sound by the std definition at crates/elab/src/std/List/Toolkit.sw:303. The change: in the `range_from_call` branch, fire when `count` is syntactically `(b - a)` and `start` is `a` (structural equality of the two `a` expressions after strip_brackets), with the fix class convertible; the diagnostic builds `a ..< b`. Then the sweep. Sites: crates/elab/src/std/List/Sort.sw:12 (`Nat.span`), Split.sw:257, 341 and the `List.isRunNoEdge`/`closeRunSum` statements restated; AoC sites (28 files mention `rangeFrom`, most with a plain count: stay). Std statement changes move hashes and pins: orchestrator checks the restated statements one by one (D2436). The lint half is Sonnet S; the sweep M, same lane after. One more check before starting: whether `lint --std` and the L-RANGE "library file that doesn't load Int/Range.sw" rule (SW-6934) allows it inside Toolkit.sw's own neighbours.

## SW-6591 (sum-by Set/Map)

Partly done. SW-6573 (fd540bc5b) made `(s.toList.map f).sum` and `(m.toList.map f).sum` fire with a note naming `s.sumBy f`, and `List.sum (xs.map f)` is covered. The fix keeps the list because the lint doesn't know the result is `Nat` (docs/codes/L-SUM-BY.md says so). Remaining: (a) record the zonked result type of the function argument (dot.rs `note_dot` / lint facts) so the fix can write `s.sumBy f` on `Nat`; (b) probe K.sw: `List.sum (List.map xs f)` (the prefix call form, `List.map xs f`, not a dot call) gives no hint (line b of the probe was quiet; lines a, c, d fired). Probe the docs' claim "`List.sum (xs.map f)`" is the dot form, so (b) is a different shape. Sonnet, M (facts plumbing and fix class: `Set.sumByToList` proves the result equal, class proved-equal). No Matt (decided on SW-6573).

## SW-6830 (chain lint fixes)

Not reproducible: done by SW-6846 (c4430cc5e, "fix trial accepts a result that raises a new hint with its own fix and applies it next round"). Probe in p2: `lint --fix=bounded-forall,subset --dry-run` on `∀ (x: Nat) => x ∈ xs → x ∈ ys` over a `List`, a `Set`, and inside a theorem hypothesis ends at `xs ⊆ ys` in round 2 for all three (6 fixes, 0 refused); `--fix=bounded-forall` alone also keeps the fix (round 1). The only part of the title not shown: "--fix=subset has no fix for a typed binder": `L-SUBSET` is quiet on `∀ ((x: Nat) ∈ xs) => x ∈ ys` by design (docs/codes/L-SUBSET.md says a binder written with a type is bounded-forall's to fold first; and bounded-forall only keeps a type when it differs from the elements', which I couldn't build). I couldn't find the 22 original cases (the lintscan files are from 13 Dec and only list 3 L-SUBSET hints). Suggest: close as done by SW-6846 after one `lint --fix=bounded-forall,subset --dry-run` of a namespace that had them, checked by the lane that closes it.

## Clash map

- lint.rs (every lint but 5959 touches it, in different functions): SW-5229 (`named_arguments`), SW-5076 (`take_apart`), SW-5344 (`definition_alts_kind`), SW-6840 (range), SW-6591 (`sum_by`), SW-6517 (`note_lint_performed`). Textual conflicts unlikely if each stays in its function; run at most two lint.rs lanes at once.
- lint_match_some.rs and lint_let_else.rs: SW-5344 and SW-6821 (block_tails/whole-body rule shared); run one after the other.
- check.rs, effects.rs: SW-6517 alone.
- membership.rs, queue.rs: SW-5829 alone (and blocked).
- crates/driver fixes.rs: SW-5959 (new fix shape), SW-6591 (fix class), SW-5344 if (a).
- crates/elab/src/std/List/*.sw: SW-6840's sweep (Sort.sw, Split.sw); no other ticket here.
- docs/codes/*.md and docs/syntax.md lint table: every ticket that changes a hint's firing; trivially mergeable except the one line per lint.

## Suggested order for today

1. Fixups, no lane: drop the unused allow at docs/guide/examples/proofs.sw:544 (SW-5344), close SW-6830 and SW-5882 (with Matt's nod on 5882), close or XS SW-5076.
2. D question to Matt: SW-5229 (which calls stay quiet), SW-6821 option 1 (a hint with no fix).
3. Sonnet lanes, parallel and not clashing: SW-6840 (lint then sweep), SW-5959, SW-6591.
4. Opus lane: SW-6517; later SW-5344 (b) after design.
5. Hold: SW-5829 (needs SW-5825).
