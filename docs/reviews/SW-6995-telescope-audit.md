# SW-6995: code that assumes the context is a telescope

A case split substitutes the scrutinee variable's value, a constructor
applied to fields bound after every hypothesis, into the types of the
hypotheses already in scope (`matching.rs` `kernel::substitute_folded` over
`cx.types`, `families.rs` `enter`, `lib.rs` `check_tree`,
`decide_match.rs`). So after a split, `cx.types[l]` may mention levels
above `l`: the checker's context is not a strict telescope. SW-6994 fixed
one site that read a hypothesis's type back at its own level
(`matching.rs` `wanted_context`).

The audit grepped `crates/elab` and `crates/lsp` for `types[`, every
`quote*`/`normal_at`/`quote_or_written` call with an explicit level,
truncated contexts (`env[..k]`, `types[..k]`, `names[..k]`,
`Ctx::from_parts` on a prefix), and scans of "the hypotheses after `x`"
(`x + 1..n`). `crates/lsp` reads no context types itself: it goes through
the elaborator's goal and hover data, covered below.

Safe means: the type is read at the whole context's level (`cx.level()`,
`cx.quote_folded`, a draft's `env.len()`), or the code already orders by
dependencies rather than by level.

| Site | File:line | Verdict | Reason | Test |
|---|---|---|---|---|
| `cases` substitution (`substitute`): which hypotheses `x` reaches | crates/elab/src/cases.rs:3131 | incomplete, not fixed | Scans only levels after `x`, in one forward pass: a hypothesis before `x` that a split refined to mention it, or one that mentions a later reached one, isn't copied. It stays as it is, still well-typed (no panic, no bad term), but `cases` can't use it with `t` in place of `x`. Widening the scan to every level until nothing more is reached changed the hash of `cases-goal-sides`'s `onEdge` (and its `%match4`-`%match7`), so it was left out of this lane: a finding. | - |
| `cases` substitution: order of the copies | crates/elab/src/cases.rs:3167 | **bug, fixed** | Copies were bound in level order, so a refined hypothesis's copy (`hp: p [i, ..rest]`) came before the copies of the fields it mentions, and reading its type back panicked ("variable at level 18 read back with 15 in scope"). Now the lowest level whose dependencies are placed comes next (level order when the context is a telescope, so no proof term changes there). | examples/accept/cases-refined-earlier-hypothesis.sw (panics before) |
| `byFacts` substitution (`Facts::substitution`): dependents of `x` | crates/elab/src/facts.rs:1553 | **bug, fixed** | Looked for non-fact dependents of `x` only after `x`. A refined `hp: p [z, ..rest]` before the field `z` was missed, so with the goal mentioning `hp` the substitution went ahead and built an ill-typed goal (`E-TYPE-MISMATCH: expected p [z, ..rest], but this has type p [z, ..rest]`). Now every level but `x` is looked at; the substitution is blocked and the other side is replaced, which closes the goal. | examples/accept/facts-refined-earlier-hypothesis.sw |
| hidden-equation memo key (`wanted_context`) | crates/elab/src/matching.rs:3027 | safe (SW-6994) | Fixed by SW-6994: reads at `cx.level()`. | match-hidden-equation-refined-hypothesis.sw |
| generalised `match`: `read_type`, occurrence test | crates/elab/src/matching.rs:1673, 1920, 1268, 2277 | safe | `base` is `cx.level()` at the `match`, before anything is bound. | - |
| generalised `match`: copies' binding order | crates/elab/src/matching.rs:3783 | safe | `dependency_order(&copied, mentions)` / `taken_order`. | - |
| generalised `match`: ill-typed-argument note, `at(depth)` prefixes | crates/elab/src/matching.rs:4542 | safe | Reads only the variables the generalisation added (scrutinees, equations, copies), which are bound in dependency order. | - |
| `WaitingMatch::resume` rereads | crates/elab/src/matching.rs:1976 | safe | `cx.quote_folded` at the whole level. | - |
| hole goals: `hole_of`, `scope_entries`, `arm_goal` | crates/elab/src/goals.rs:835, 990 | safe | Types kept as values; listed through `dependency_order` (goals.rs:1244), which reads at `cx.level()`. | - |
| let as written in a goal (`names_a_let`, `print_hypotheses`) | crates/elab/src/goals.rs:1611 | safe | Prints the `let`'s own written type, a term made at its level, with `names[..level]`; refinement doesn't change it. | - |
| goal snapshot (pasted lemma, `goal_snapshot_of`) | crates/elab/src/goals.rs:2677 | safe | Reads at `p.names.len()`, orders by needs. | - |
| goal assumption (`goal_type`) | crates/elab/src/assume.rs:403 | safe | Reads at `p.level`, orders by needs. | - |
| arm display (`replay`, `Solved::get`, `shown_level`) | crates/elab/src/arm_display.rs:94, 442, 740 | safe | Reads with every split's fields in scope (`scope.len()`, `cx.level()`); all reads are `.ok()?`. | - |
| lifting: `proof_captures` | crates/elab/src/lift.rs:545 | safe | Reads at `cx.level()`. | - |
| lifting: captures' closure and parameter order | crates/elab/src/lift.rs:2676, 3303 | safe | Types read at the draft's whole level (`d.env.len()`); captures are ordered by their types' dependencies (lift.rs:2750ff, E-MATCH-MOTIVE on a cycle), and the helper's Π is built from that order. | - |
| lifting: `let` normal forms | crates/elab/src/lift.rs:2400 | safe | Already allows a value's normal form to mention fields bound after the `let`. | - |
| `match induct` motive | crates/elab/src/induct_match.rs:382 | safe | `base` is `cx.level()`. | - |
| equation lemmas' telescope (`equations.rs` arm probe) | crates/elab/src/equations.rs:3151, 3223 | safe | Reads at `depth = cx.level()`, builds the telescope by dependencies (`tele`). | - |
| `untouched::levels` | crates/elab/src/matching/untouched.rs:95 | safe | Treats a mention at or above `base` as touching. | - |
| `as_written` types | crates/elab/src/matching/as_written.rs:412 | safe | `cx.quote_folded`. | - |
| `ignorable_arguments` | crates/elab/src/check.rs:7556 | safe | Written for this case (SW-416): reads every type at `cx.level()`. | - |
| `Ctx` error and equation displays (`check.rs` 2540-3180) | crates/elab/src/check.rs | safe | `level = self.level()`. | - |
| `families::enter` | crates/elab/src/families.rs:955 | safe | This is the refinement itself; the caller restores values before resetting. | - |
| `cases` other passes (`waited_for`, `is_fact`, closers) | crates/elab/src/cases.rs | safe | Values forced or read at `cx.level()`. | - |
| `rewrite`, `auto`, `omega`, `walk`, `patlet`, `dot`, `effects` reads of `cx.types[l]` | various | safe | Forced as values or read at `cx.level()`; a written type (`Written::Here`) is evaluated in `env[..level]`, which only yields values. | - |
| number-pattern note (`depends`) | crates/elab/src/lib.rs:9055 | minor, not fixed | Whether a hypothesis mentions the split variable looks only after it, so a refined earlier hypothesis doesn't add the "number patterns only test values" note to an error. A missed note, no panic or wrong term; filed as a finding. | - |
| `equations/induct.rs` overlap types | crates/elab/src/equations/induct.rs:3744 | safe | Its own telescope (`types` built by the equation compiler), not the checker's context. | - |
