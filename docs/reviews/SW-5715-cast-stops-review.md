# SW-5715 (cast stops: F1 and F2 of the December kernel audit): review

Reviewed: `lane/SW-5715` at `0570648e5`, `git diff main...lane/SW-5715` (8 files, +273 −25).
Reviewer: Fable, 3 Dec 2026. Probes used the worktree's existing release binary
(`target/release/stitchwort`, built 11:40) on four runtimes: native (the default), `--machine`,
`--reference` and `--js`.

## Verdict: merge after one small fix; one follow-up ticket

- **Soundness (question 1): yes, as far as I could break it.** 15 attempts to get a `?`'s proof
  past a cast, by reading the code and by running, all stopped on all four runtimes. I found no
  program that runs on and prints a wrong value.
- **Over-stopping (question 2): gated correctly, but the lane widens an existing over-stop.** A
  program with no `?` in what is loaded never stops (`CastStops::of` returns `None`). But the
  gate is "a `?` anywhere in the loaded environment", not "the program relies on a `?`". One of
  17 example programs, given an unused `theorem zz: Nat = Bool := ?`, now stops where `main`'s
  binary ran it. Loud, not silent, so not a blocker; it needs a follow-up (below).
- **Docs (question 3): accurate**, with two wording nits.

### Fix before merging

1. **A doc comment went to the wrong test** (`crates/cli/tests/tools/open_goals.rs`). The new
   test was inserted between the two-line doc comment "A test that only mentions a theorem with
   an open goal ... isn't affected." and the test it describes
   (`a_test_that_mentions_an_unfinished_theorem_still_runs`). Those two lines now head the new
   test's doc, and the old test has none. Move the new test above that comment.

### Follow-up ticket (not this lane)

2. **Gate the stops on the program, not the environment.** A program whose entry point relies
   on no assumption (`assumption::relies_on` over the entry, the walk the up-front warning
   already uses) cannot have a hole's proof reach any cast, so it needs no stops. Today such a
   program gets no "this program contains N holes" warning and then stops at an untraced cast
   with ``reached `?` at …`` naming a theorem it never uses. See "Over-stopping" for the
   reproducer. Before the lane this happened only for a proof read from a field at the cast;
   the lane adds casts through any lemma that reads a proof field, and matches on an indexed
   proof taken from a field. Working with holes in the file is the default workflow (D3817),
   so this is worth doing soon. A multi-export build would take every export as a root.

## Question 1: is the analysis a sound over-approximation?

### By reading

A cast's proof is a closed term over three things, and each is covered:

| What the proof mentions | How it is judged | Sound because |
|---|---|---|
| A definition | `relies` (reaches an assumption), or the new `extracts` (it, or anything its body reaches, reads a proof field by `Proj` or `Case`) | A hole-free definition applied to data can only return a hole's proof by taking it out of the data, which needs a field read somewhere in what it reaches. `extracts` follows every `Term::Def` in `body` and `run_body`. |
| A variable | A definition's parameter: fixpoint over every direct call. Lambda-bound proof, erased field of a `case`: untraced. Data variable: clean. `let`: its value. | `Prop` and `Type` are separate universes (`E-UNIVERSE` on `Option (Nat = Bool)` and `Pair (Nat = Bool) Nat`, probed), so a data variable can't itself be a proof; a proof it carries comes out through an erased field. |
| A field read (`Proj`) of an erased field | Untraced | Direct. |

Two things I checked specifically:

- **`Term::subterms` does not visit a `Case`'s scrutinee** (it is an index, not a `Var`
  sub-term), so `mentioned` would miss a proof variable that is only matched on. This is not
  reachable: a `case` only appears in a definition's case tree (`docs/core.md`, "Proof marks"),
  never inline in a `J`'s proof, and a match in a proof is a call of a definition whose
  argument is visited. Worth a line in `mentioned`'s doc, since the function's soundness
  depends on it.
- **Every place a runtime takes the branch of a `case` on an erased proof asks `stop_match`.**
  `value.rs` `branch_asked`, `rt/src/lower.rs` `case` (shared by native and `--machine`), and
  `js/src/codegen.rs` `tree`. The other `Sort::Prop` sites in `rt` and `js` are constructors
  (erased), `is_identity_match` and `hole_path_into` (both return early for a proposition), and
  `passed_through` (unboxed records, never propositions).

On copies (the lane's "judged by proposition, not by site"): the per-definition fixpoint is
context-insensitive, so a rebuilt `case` is either a copy of a flagged one, in which case its
proposition is in `matched` and every copy stops, or of one clean under every call. Sound. Cost:
once one `case` on a proposition is flagged, a rebuilt copy of a clean `case` on the same
proposition stops on the lowered runtimes but not on `--reference`. I could not produce that
divergence (see `soundM` below, where all four agree), but it is possible in principle.

### By running

`/private/tmp/claude-550/-Users-agent-repos-mdr-stitchwort/8230e28a-2fab-4832-920d-c5160adb7e00/scratchpad/sw-5715-review/p1/src/Probe/B.sw`
and `C.sw` in the same folder. Each entry would print `a` or `b` if a cast along
`? : Nat = Bool` or `? : Same Nat Bool` ran. All stopped with `[E-UNREACHABLE] reached `?``,
exit 1, empty stdout, on native, `--machine`, `--reference` and `--js`:

| Entry | Shape |
|---|---|
| `ho` | the cast under a lambda, handed the hole by a higher-order caller |
| `hoValue` | the casting function passed as a value |
| `mapped` (B) | partial application `castBy natIsBool` through `List.map` |
| `rec` | recursion carrying the proof to the cast |
| `letBound` | `let h := natIsBool` then `J … h` |
| `boxed` | proof in a constructor, taken out by a match in running code |
| `boxedS` | an indexed proof in a constructor, then the indexed match |
| `flipped` | indexed proof through a theorem that matches on it (`flip sameBN`) |
| `wrapped` | indexed match behind a clean wrapper definition |
| `viaToEq` | `Same` to `=` by a theorem, then `J` |
| `viaToSame` | `=` to `Same` by `J` in a theorem, then the match |
| `fnField` | the casting function stored in a record's field |
| `mapped` (C) | indexed match under a lambda passed to `List.map` (a `case` the specialiser may rebuild) |
| `wrapRun` | indexed proof inside a proposition without indices, then the indexed match |
| `mutual` | mutual recursion carrying the proof |

Refused by the checker, so not runnable at all: a proof in a polymorphic container
(`E-UNIVERSE`), and a match on `h: Same Nat Bool` with concrete indices (`E-INDEX-STUCK`), which
means an indexed match that runs always has variable indices and so a parameter the fixpoint
traces.

Not tried: an existential (its eliminator binds the proof by a lambda, which is untraced by
construction), an empty proposition (`? : False`; a match on it has no branch and `stop_match`
declines, so the run would end as an impossible branch rather than a wrong value, but I didn't
find the surface syntax to run it), and ability handlers.

## Question 2: does it stop legitimate runs?

- **No `?` loaded: no stops.** `CastStops::of` returns `None` unless some definition has an
  assumption, and an assumption is only an open goal or an error stand-in
  (`globals.rs`, `AssumptionKind`); axioms don't count. A hole in a namespace the program doesn't
  load has no effect (`p2`, `Probe.Clean` beside `Probe.Hole`: all three entries print `4` on
  both binaries).
- **A `?` loaded but unused: more stops than before.** `p2/src/Probe/Same.sw` has an unused
  `theorem unrelated: 1 + 1 = 3 := ?` and three hole-free casts:

  | Entry | Cast | `main`'s binary | Lane's binary |
  |---|---|---|---|
  | `viaField` | `J` along a field matched out there | stops | stops |
  | `viaLemma` | `J` along `proofOf b`, a proved theorem that matches on the box | prints `4` | stops |
  | `viaMatch` | match on an indexed proof taken from a constructor | prints `4` | stops |

  None prints the "this program contains N holes" warning, and each stop names `unrelated`.
- **In the examples:** I appended an unused `theorem zzHoleProbe: Nat = Bool := ?` to the 17
  `examples/accept` programs with a `main` that use casts, quotients, maps, arrays or `Fin`,
  and ran each on native, `--reference` and `--js`. 16 ran as before. `quot-protomap.sw` stops
  at `J (y p => Nat) 0 (ProtoMap.sizeToList forwards)` on all three, after printing eight
  lines; `main`'s binary runs it to the end. That is the F1 rule doing what it says
  (`ProtoMap.sizeToList` reaches a proof-field read), on a program that relies on no hole.
- **Shared helpers:** `soundM` and `soundWrap` in `B.sw` (a cast along a proved `Same Nat Nat`
  through `carry`) stop, because `carry` is also called with a hole elsewhere in the file and
  parameters are judged per definition. Documented in the module doc, the same on all four
  runtimes, and the same rule `J` already had. `soundJ` (a direct `J` along a proved theorem)
  prints `4` everywhere.

So the over-approximation costs most where the lane says it does, and follow-up 2 removes the
case that will surprise people: a stop in a program that has nothing to do with the hole.

## Question 3: the docs

- `docs/core.md` ("Running a program"): accurate. It names both kinds of cast and the three
  untraced sources, including "by any definition that proof mentions".
- `docs/syntax.md` and `docs/guide/10-proofs.md`: accurate, and the guide's sentence is the
  right size for a reader.
- Nit, `cast_stops.rs` module doc: "there or anywhere in a definition the proof mentions, or
  one that mentions:" has lost its object ("or one that definition mentions"). 
- Nit, all three docs say "in a program with holes". What the code does is "with a hole in
  anything loaded with the program"; if follow-up 2 is done the docs become exact, otherwise
  `syntax.md` should say so.

## Smaller notes (no action needed for this merge)

- `found.insert` overwrites. If the elaborator ever shares one proof `Rc` (or one branches
  slice) between two sites with different environments, the later walk's verdict wins, and it
  could be the clean one. Keeping `Some` over `None` on insert would make that safe at no cost.
  Not new in this lane for `J`; the lane extends the same keying to `case`.
- `peel` returning `None` (a body with fewer lambdas than the arity) skips the body silently.
  For a `J` the copy rule is conservative; for a `case` the fallback is `matched`, which is
  not. I believe it can't happen; an `overflowed = true` there would make it not matter.
- `extracts` memoises only the root on a positive answer, so a chain of definitions that all
  reach one extracting leaf is re-walked from each. Fine at today's sizes.

## Tests run

- `task test:one -- a_cast_through_a_definition_or_by_a_match_stops_the_run` (the lane's new
  test), with 2 threads and `nice -n 19`: **passed** (14.7 s, 1 of 1), after a roughly
  two-minute build of the test binary in the worktree's `target/` (no source file touched).
- The probes above, about 110 single `run` commands, each a second or two.

## Working friction

- **`examples/` has no folder of runnable programs to borrow.** I guessed `examples/run`, then
  found from `examples/README.md` that runnable ones are the `accept/` files with a `def main`.
  About 2 minutes. A line in the brief ("to test over-stopping, add a hole to
  `examples/accept` files with a `main`") would have saved it.
- **Empty proposition syntax.** `False` is `Bool`'s, and a `match` with no arms is `E-PARSE`; I
  didn't find how to eliminate a proof of an empty proposition from the crib and dropped the
  probe. About 2 minutes. The crib could name the empty proposition and its eliminator.
- **`List.map` takes the list first, and it's `List.foldLeft`.** One wasted check each; under a
  minute. Not worth a doc line.
- **My first probe runner printed the goal warning instead of the result**, because `run`
  writes the open-goal report to stderr ahead of the stop. One rerun of 60 commands, about
  1 minute. No change needed.
