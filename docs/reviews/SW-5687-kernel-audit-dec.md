# SW-5687: soundness audit of the kernel's changes since 19 November 2026

Fable paper audit, 3 December 2026, of `main` at `963c9f154`, using main's
release binary built at 10:32 that day. I read the kernel diffs and ran
small probes (`check`, `run`, `test`, `audit`, `doc`, one file or project at
a time, `STITCHWORT_JOBS=2 nice -n 19`). Nothing was built, and no test
binary was run. The elaborator stands between a `.sw` probe and the kernel,
so a probe shows that the whole checker refuses something; what the kernel
alone would do with a term the elaborator refuses comes from reading the
code.

## Verdict

**I found no way to make the kernel accept something false.** All 136
programs of `examples/soundness/` still fail with the code each expects,
and over 100 new attempts at `Void` or a false equation were all refused
(the probes are in `docs/reviews/SW-5687-probes/`).

Three bugs turned up beside the kernel. None lets a false theorem check,
and `audit` is right in all three.

| | Finding | Kind | Severity | Confidence |
|---|---|---|---|---|
| F1 | A cast along a hole's proof runs unstopped when the proof reaches the cast through a definition applied to data | a run with holes prints a wrong value (D3820 broken) | medium | high (reproduced) |
| F2 | A `match` on a hole's proof of a user's own indexed proposition is a cast with no `J`, which nothing stops | same | medium | high (reproduced) |
| F3 | `doc` says "time O(1), proved" for a bound whose proof relies on another theorem's `?` | a false "proved" label | medium | high (reproduced) |
| F4 | A `new` type can't be used in a recursive group: `E-AMBIGUOUS` | refuses a legal program | low | high (reproduced) |
| F5 | The reference evaluator panics (`E-INTERNAL`) on F1's and F2's programs | crash on the same path | low | high (reproduced) |

## What the 158 commits are

`git log --since=2026-11-19 --no-merges -- crates/core/src` lists 158. By
what they change:

- **Rules of the logic** (rules I, F, K and S, sealed and stated theorems,
  eta for partial applications, the level checks): each already has a Fable
  or Opus review in `docs/reviews/` (SW-4673, SW-4674, SW-4686, SW-4690,
  SW-4728, SW-4732, SW-4735, SW-4763, SW-4796, SW-4914, SW-4679). I didn't
  repeat them; I tried their interactions with the newer changes (below).
- **Eta by shape** (SW-1851): reviewed on 1 December
  (`SW-1851-eta-by-shape.md`), with probes for most shapes. I added the
  angles it didn't take: index unification's occurs check, indices that are
  projections, compact `Char`, `Text` and `Float` indices, quotients, and
  termination through pairs.
- **How deep evaluation is done** (SW-4865, SW-4878, SW-4881, SW-4896,
  SW-5120, SW-5127, SW-4920, SW-5650): same steps in a loop or on the
  machine's stack. Reviewed (SW-4865, SW-4878, SW-4881, SW-4896), or read
  here (item 6).
- **Runs with holes** (SW-5017, SW-5253, SW-5300): run time only. SW-5017
  is reviewed; cast stops were not, and F1 and F2 are there.
- **Cost bounds** (SW-5563 to SW-5605): the kernel gained helpers that say
  what counts as a call (`Env::is_if_glue`, `row_glue`,
  `is_effect_plumbing`) and a call counter in the reference evaluator.
  None is read while checking.
- **Printing, hashes for the rename tool, metrics, messages**: about half
  the commits. The rename tool's hashes with names put back
  (`hash.rs`, `Mode::Renamed`) are kept in the `Renaming`'s own table, not
  in `caches.hashes`, so they can't reach a pin or the check cache.

## 1. Record eta by shape (SW-1851, SW-5455)

**Sound as far as I found.** The kernel change is one deleted condition in
`check::qualifies_for_eta`; rules 1 and 2 and `Proj`'s typing are as they
were on 7 November. SW-5455's kernel part is an error-path helper
(`stuck_on_field`).

What I read, beyond the 1 December review:

- **Index unification** (`unify_index.rs`). With eta, `p = (p.fst, p.snd)`
  is true, so a cycle rule ("a variable can't equal a constructor that
  contains it") would be unsound. There isn't one: a failed occurs check is
  `Stuck`, never `Conflict`, and deletion runs first, so the equation is
  deleted by conversion. Conflict needs two different constructors of one
  data type, which a one-constructor type never has. A constructor against
  a projection is stuck.
- **Conversion's worklist** (`value.rs:6299-6326`). Rule 1 pushes the field
  pairs in reverse, so they are taken left to right, and each pair's own
  parts are done before the next field: a later pair is only compared once
  the earlier ones are equal, which is what gives it one type.
- **A stuck term of another type with the same shape.** Rule 1 on `MkSpan a
  b` against a neutral `n: Pair` needs `a ≡ Proj(Span, 0, n)`. Spines
  compare projections by type and index (`value.rs:6530`), and `infer_proj`
  refuses `Proj(Span, 0, n)` for `n: Pair`, so no well-typed `a` matches.
  A proof field is skipped only between a constructor and its own type's
  projection.
- **Termination** reads terms, not values: a `Proj` gives no descent.

Probes (in `docs/reviews/SW-5687-probes/`; all refused unless
marked accepted):

| Probe | What it tries | Result |
|---|---|---|
| `a01-cycle.sw` | `p = (p.fst, p.snd) → Void` by an absurd pattern, then applied to `(0, 1)` | `E-NOT-EMPTY` |
| `a02-cycle-swap.sw` | the same with `(p.snd, p.fst)`, true at `(1, 1)` | `E-NOT-EMPTY` |
| `a03-cycle-wrap.sw` | the same through two nested one-constructor types | `E-NOT-EMPTY` |
| `a04-index-proj.sw` | `type At: Nat → Type = \| Mk (q: (Nat, Nat)): At q.fst`, then `At 0 → Void` with no cases | `E-INDEX-STUCK` |
| `a05-index-pair.sw` | `MkP (p: (Nat, Nat)): At2 p.fst p.snd`, then `At2 0 1 → Void` | `E-INDEX-STUCK` (and a true lemma over `At (0, 1)` accepted) |
| `a06-param-prop.sw` | a proposition as a `Type` parameter, so a data field holds proofs | `E-UNIVERSE` |
| `a09-proof-field.sw` | a data field beside a proof field: `s = t`, `s = t` from `s.n = t.n`, a wrong third field | three `E-REFL`; `s = MkSmall s.n h` accepted |
| `b01-text.sw` | 14 false equations about an unknown `Text` (`t = ""`, `t.length = 0`, `MkText ['a', ..t.chars] = "a"`, `==` both ways, `++`) | all refused; `MkText t.chars = t` accepted |
| `b02-char.sw` | 15 about an unknown `Char` (`c = 'a'`, `c = d`, `==` and `<` both ways, `c = d` from equal codes) | all refused; `MkChar c.code c.valid = c` accepted |
| `h01-index-compact.sw` | 12 empty matches on inhabited families indexed by `Char`, `Text`, `Float` and pairs (`IsT ("a" ++ "b")` for a constructor at `"ab"`, `IsF (Float.sqrt 0.25)` at `0.5`, `IsP (p.fst, p.snd)`) | `E-NOT-EMPTY` or `E-INDEX-STUCK`; the two truly empty ones accepted |
| `q01-quot-eta.sw` | a quotient of pairs: `Quot.mk p = Quot.mk (p.snd, p.fst)`, related representatives equal by computing, any two quotient values equal, a record holding a quotient, empty matches on a quotient index | 7 `E-REFL`, 2 `E-INDEX-STUCK`; the two eta equations accepted |
| `t01-term.sw` | 13 loops through pairs: swap the halves, rebuild the pair, recurse on a projection of a tree's pair of children, a wrapper round the same tree, a pair whose first half shrinks while the second grows and feeds back | 13 `E-TERMINATION` |

Rule K and rule S with eta: a cast or a one-shape match fires on ends or
indices that are equal by eta (`p` and `(p.fst, p.snd)`), which is true in
the model; `examples/soundness/proof-irrelevance-31` to `-43` still fail
as expected, and I found no shape where eta makes ends equal that aren't.

`d01-sqrt.sw` compares `Float.sqrt`'s native (SW-3788, 19 November, held
from eta like the other float natives) with its model `Float.Model.sqrtBits` on
50 bit patterns: zeros, subnormals, the largest finite, powers of two,
neighbours of perfect squares, infinities, NaN. 49 agree. The one that
differs is `0x7FF0000000000001`, which isn't a valid `Float` bit pattern:
`Float.ofBits` turns it into the NaN before `sqrt` sees it, and I had
applied the model to the raw bits. Not a bug.

## 2. `byComputing` checked glued after strict evaluation runs out of frames (SW-4896)

**Sound; reviewed on 29 November** (`SW-4896-kernel-review.md`), which goes
through every piece of state the aborted attempt could leave. I have
nothing to add from the code. Probes: `c01-deep-false.sw` (`count 2000000 =
2000001`) and `c02-deep-false2.sw` (both sides deep and one apart; one off
at 2,500,000; `==` giving `False`; a parity of a deep count) are `E-REFL`,
or `E-RESOURCE` for the last. The elaborator refuses these before the
kernel sees them, so they test the whole checker, not the fallback alone;
the kernel test `a_refl_body_too_deep_to_compute_strictly_is_checked_glued`
is what tests that.

## 3. Cast stops (SW-5253, SW-5300)

**Run time only: the kernel never reads them.** `CastStops::of` is called
from `crates/driver/src/run.rs:299` and cleared at `:1125`; the one reader
in the evaluator is `value::stop_at_cast`, on a cast taken on an erased
proof while a program runs, and it can only stop a run. Checking never
trusts a cast because of this analysis. Whether a theorem relies on a hole
is still read off checked terms (`assumption::relied_on`), and `audit`
failed everything it should in every probe.

**But the analysis under-approximates in two ways**, so a program with
holes can run a cast along a false assumption and print a wrong value,
which is what D3820 set out to stop. `docs/syntax.md` promises: "In a
program with holes, a cast whose proof can't be shown to rely on none stops
too".

### F1. A proof that leaves its record inside a definition (medium)

`cast_stops.rs:176-196` (`mentioned`): a cast's proof is clean when every
definition it names relies on no hole and every variable in it is clean. A
data variable is always clean (`env` holds `None` for it), on the grounds
that "a proof it carries comes out through a field", which `mentioned`
catches as a `Proj` or a `case` field. That misses a field taken *inside
a callee*: in `J … (proofOf b)`, `proofOf` relies on no hole and `b` is
data.

```
namespace Prog

theorem natIsBool: Nat = Bool := ?

type Box = | MkBox (h: Nat = Bool)

-- The proof leaves the box inside a definition, not at the cast.
def proofOf (b: Box): Nat = Bool := match b with
  | MkBox h => h

def via (b: Box) (n: Nat): Bool := J (t p => t) n (proofOf b)

theorem proofOfT ∀ (b: Box): Nat = Bool := match b with
  | MkBox h => h

def viaT (b: Box) (n: Nat): Bool := J (t p => t) n (proofOfT b)

def viaDef(): {IO} () := if via (MkBox natIsBool) 7 then IO.print "a" else IO.print "b"

def viaTheorem(): {IO} () := if viaT (MkBox natIsBool) 7 then IO.print "a" else IO.print "b"

def shown(): {IO} () := IO.print "${via (MkBox natIsBool) 7}"
```

`stitchwort run Prog.viaDef` and `Prog.viaTheorem` print `b` and exit 0;
`Prog.shown` prints `False`: `7` used as a `Bool`. Expected: ``reached `?`
at src/m.sw:3:34``, exit 1, as `Prog.field` does in
`a_cast_along_a_hole_stops_the_run_where_it_is_reached`
(`crates/cli/tests/tools/open_goals.rs:476`). With `--reference` each
panics instead (F5). I ran the interpreter and `--reference`; not native
code or `--js`, which read the same table.

Fix (S to M, Opus: it decides what a run trusts): in `mentioned`, a data
variable counts as clean only if its type can hold no proof: no field of
it, at any depth, is erased, and it isn't a function. Otherwise it counts
as untraced, as a lambda-bound proof does. The same goes for a `let` bound
to data. The test is F1's program added to the existing one's `stops`.

### F2. A match on a proof of the user's own equality (medium)

`cast_stops.rs` looks only at `Term::J` (`stop`, and `walk`'s first arm);
its `Case` arm walks the branches. A proposition with one constructor,
only proof fields and indices may be matched into data (rule S,
`E-PROP-ELIM`'s exception), and its branch is checked with the indices
identified. Run on an erased proof, that `case` takes its branch: a cast
with no `J`.

```
namespace Prog

-- An equality of the user's own: matching on its proof is a cast with no `J`.
type Same (a: Type): Type → Prop =
  | Here: Same a a

def carry [a b: Type] (h: Same a b) (x: a): b := match h with
  | Here => x

theorem natIsBool: Same Nat Bool := ?

def direct(): {IO} () := if carry natIsBool 7 then IO.print "a" else IO.print "b"

def shown(): {IO} () := IO.print "${carry natIsBool 7}"

test "carried" := carry natIsBool 7
```

`run Prog.direct` prints `b`, `run Prog.shown` prints `False`, both exit 0.
`test` does better: "not run (no result: it got stuck, as if on a proof
that can't exist, and it relies on `natIsBool`'s goal)".

Fix (M, Opus): treat a `case` on a proof of an indexed proposition, in a
definition whose result is data, as a cast: the scrutinee is its proof,
traced as `J`'s is, and each runtime stops there when it may rely on a
hole. A `case` on a proposition without indices refines nothing and needs
no stop. `docs/core.md`'s **Running** paragraph and `docs/syntax.md` should
then say "a `J`, a `rewrite` in code, or a match on a proof of an indexed
proposition".

### F5. The reference evaluator panics on both (low)

`run --reference` on F1's and F2's entries ends with `E-INTERNAL`:
``internal error: `lift` of something that isn't a computation``
(`crates/core/src/step.rs:331`), or `entered unreachable code: a Text
value` (`crates/driver/src/run.rs:1096`) for `shown`. It is the same wrong
value reaching code that assumes well-typed input, so fixing F1 and F2
removes these two; I mention it because a panic there is the only thing
that showed the problem at all on that evaluator.

## 4. One-field records named by their constructor (SW-5322)

**Nothing new for the kernel to trust.** A `new` type is declared through
the same `declare_data_group_as` and `define_data_group` as any record;
the kernel's only new code is `Data::new_type` (`globals.rs:619`), read by
the printer. Positivity, universes and eta come from the declaration as
for every type.

Probes: `n03-prop.sw` (`type Claim = new (0 = 1)`: two values aren't equal
by computing, since a type whose only field is a proof has no eta);
`n04-eta.sw` (`GuardId g.value = g` accepted; `g = h`, `GuardId 1 =
GuardId 2`, `g = GuardId 0`, `==` and `<` giving the wrong answer, a
`GuardId` passed as a `Minute`, an empty match on `IsG (GuardId 1)`: all
refused; the empty match on `IsG (GuardId 2)` for a constructor at
`GuardId 1` accepted, correctly).

### F4. A `new` type can't be in a recursive group (low)

```
type Neg = new (Wrap → Void)
type Wrap = | MkWrap (n: Neg)
```

gives ``[E-AMBIGUOUS] `Neg` could mean `Neg` or `Neg.Neg` `` in `Wrap`, as
does `type Bad = new (Bad → Void)` in itself, and the harmless `type Rose =
new (List Wrap2)` with `type Wrap2 = | MkW (r: Rose)`. Outside a group the
name resolves (a family indexed by `GuardId` checks). So these are refused,
which is safe, but for the wrong reason, and the legal one can't be
written. The non-positive ones should reach `E-POSITIVITY`. Fix: S, in the
elaborator's scope for a pending `new` type (Sonnet), with these three as
examples.

## 5. Cost bounds and derived `f.time` (SW-5564, SW-5565, SW-5580, SW-5581)

**The time functions are definitions the kernel checks, not trusted
ones.** `crates/elab/src/time.rs` builds `f.time` as a term and sends it
through `kernel::define_group` (`time.rs:343`), with the termination check
as for any definition. `Cost.O g t` is an ordinary proposition, `∃ (c d:
Nat) => ∀ (x: s) => t x ≤ c * g x + d` (`std/Cost/Cost.sw`), and a bound is
a theorem about that definition. So a wrong derivation can't make the
kernel accept anything false. What it could do is make a true theorem
about `f.time` say something untrue about how `f` runs, if it
under-counted; that is a question for the cost audit
(`crates/driver/tests/proofs/cost_audit.rs`), reviewed in
`SW-5564-time-review.md` and `SW-5565-cost-stage3-review.md`.

Probes for under-counting (run from the scratch folder, values read from
`byComputing`'s notes, `work n` costing `n + 1`):

| Shape | `time 10` | By hand |
|---|---|---|
| `work` itself | 11 | 11 |
| a closure returned by `mk n`, then called | 14 | 14 |
| a lambda bound by `let`, then called twice | not generated (`E-NO-TIME`) | refused, as documented |
| work in an argument the callee ignores | 13 | 13 |
| a match on a computed value, then the same call again | 23 | 23 |
| a local definition called twice | 26 | 26 |
| `twice (Nat.add (work n)) 1` | 26 | 15: over-counted (the argument's work is charged per call of the closure; a strict run computes it once). Safe for an upper bound |
| `twice work n` | 14 | 14 |

I found no under-count. A hand-written `slow.time` can't stand in for the
derived one: `def slow.time` is `E-PARSE` for a function `slow`, and a
namespace `Prog.slow` is refused (parts start with a capital), so the
`.time` suffix that `cost_bounds::bound_line` reads names only derived
functions (or a type's own `T.time`, which is shown on the type).

### F3. "proved" on a bound whose proof relies on a hole (medium)

`crates/driver/src/cost_bounds.rs:31` labels a bound "not yet proved" only
if the bound's own proof names a `?` (`has_open_goal`); its comment says
"One relying on another theorem's `?` still reads as proved here". So:

```
namespace Prog
import Std (List, Nat, Cost)
import Std.Cost (O)

--| Quadratic: walks the rest of the list once per element.
def slow: (xs: List Nat) → Nat
  | [] => 0
  | [x, ..rest] => rest.length + slow rest

theorem slowTimeSmall ∀ (xs: List Nat): slow.time xs ≤ 1 := ?

theorem slowConstant: slow.time ∈ O (1) :=
  Cost.ofLe _ _ 1 0 (xs => slowTimeSmall xs)
```

`stitchwort doc Prog.slow` prints `time O(1), proved`. `audit` fails
`slowConstant` ("relies on an open goal"), so the logic is right and the
label is wrong. `docs/core.md` ("Why it's sound") says nothing that relies
on an assumption is ever reported as finished; hover and `doc` are where a
reader sees a bound. The same path would label a bound resting on a
declaration with an error.

Fix (S, Sonnet): in `time_bounds`, ask `assumption::relied_on` for the
theorem instead of scanning its own body, and word the line "not yet
proved (relies on `slowTimeSmall`'s `?`)", or "(relies on an error)". Test:
this program through `doc` and hover.

## 6. The rewritten walks

Read for "same steps, same order, no check dropped":

- **SW-5650, `check_ctor`** (`c3c445677`, on `lane/SW-5650`). A field that
  is itself a `Term::Ctor` is checked in the same loop. For such a field
  the loop does what `check` → `check_form` → `check_ctor` did: the nesting
  count, the expected type forced, the constructor's existence, the
  expected type being that data type with the right number of arguments,
  the field count, each field against its type with the earlier fields'
  values, then the result indices. A field wrapped in `Loc`, or any other
  form, still goes through `check`. `add_field`'s "needed" test is the old
  one. Equivalent.
- **SW-5127** (`a6b63f3d5`). `unfold_once` peels the trailing projections
  first and applies them in order after the call's one step; the recursion
  peeled the last one at each level, so it's the same sequence.
  `stuck_on_variable` is an error-path helper.
- **SW-5120** (`3377003fc`). `matches_at_once` decides whether a glued call
  is shown folded: policy for read-back, not what's equal.
- **SW-4920** (`3cbb7e233`). `Capture::values` is behind `test-bypass`; the
  worklist visits an `Await`'s upper frames later than the recursion did,
  so the order of the values differs, which the level check doesn't read.

## Other things I checked and found sound

- **Circular proofs under statements-first checking** (SW-4735, SW-4763).
  `e01` to `e03`: two theorems proving each other, a cycle through a
  definition, and a theorem proving itself are `E-TERMINATION`; two
  namespaces importing each other are `E-NAMESPACE-CYCLE`.
- **The check cache when a dependency's proof changes but its statement
  doesn't** (a scratch project, three namespaces `Lib` → `App` → `Top`, checked
  warm first). With `Lib.lemma`'s proof replaced by `?`: `check` reports
  the goal and "4 declarations rely on open goals", `audit Top` fails
  `Top.top`, `axioms Top.top` names the open goal. With a wrong proof:
  `E-TYPE-MISMATCH`, exit 1, and `audit App` fails both users ("rely on
  errors"). A cast along the sealed lemma (`cast 3 5 = 5`, rule K) checks
  only while the lemma is proved.
- **Environment switches.** The kernel and build fingerprints are fixed at
  compile time (`env!` in `driver.rs:1932`, `1952`), so nothing in the
  environment at run time makes a stale cache entry a hit.

## What I didn't reach

- The kernel alone, on terms the elaborator would never make: that needs
  kernel unit tests, which need a build. The places I'd write them: rule 1
  with a neutral of a same-shaped type (there is one test already,
  SW-5455), and `check_ctor`'s loop with a nested constructor of the wrong
  type or with too few fields at depth.
- F1 and F2 in native code and under `--js`.
- The cost audit itself, and `{Fail}` time functions (SW-5605, marked WIP).
- The soundness fuzzer (`task fuzz:soundness`) over eta by shape: a job for
  Overmind, with `examples/soundness` mutated after the additions below.
- The unifier's side of eta (`unify.rs`): it can't make the kernel accept
  anything, and the 1 December review covers it.

## Tickets to file

1. **Cast stops miss a proof taken out of data inside a callee (F1), and a
   match on a proof of an indexed proposition (F2).** Opus, one lane, 60 to
   90 min. Both programs above as tests on every runtime; `docs/core.md`
   and `docs/syntax.md` updated. F5's panics go with it.
2. **`doc` and hover call a bound "proved" when its proof relies on a hole
   or an error (F3).** Sonnet, 30 min.
3. **A `new` type in a recursive group is `E-AMBIGUOUS` (F4).** Sonnet, 30
   to 45 min.
4. **Add the new angles to `examples/soundness/`**, each paired with an
   accepted neighbour: the occurs check against eta (`a01`, `a02`), a
   constructor index that is a projection (`a04`, `a05`), compact indices
   (`h01`), quotients of pairs (`q01`), loops through pairs (`t01`).
   DeepSeek, 30 min; the files are in `docs/reviews/SW-5687-probes/`.
5. **Kernel unit tests for `check_ctor`'s loop** once SW-5650 merges: a
   nested constructor of the wrong data type, and one with a missing field,
   three levels down, expecting the same errors as at the top. Sonnet, 30
   min.

## Calls I made

- Followed the brief over `dev/briefs/review.md` where they differ: I ran
  probes with main's binary, and didn't go through the 1 November
  codebase review's findings, which this audit's scope doesn't overlap.
- Put the probes in `docs/reviews/SW-5687-probes/` (formatted), as
  SW-5239 and SW-5215 did, so ticket 4 has its files; F1 to F3 are
  `f1-cast-through-definition.sw`, `f2-cast-by-match.sw` and
  `f3-bound-relies-on-hole.sw` there (each a one-file project's `src/m.sw`).
- Rated F1 to F3 medium, not high: each needs a `?` in the program, each
  run prints a warning that it has holes, and `audit` is right in all
  three.

No questions for Matt.
