# SW-5815: naming what a derived comparison costs

Paper lane, 3 Dec 2026. Read against `main` at 52a3cdcad. Probes ran with
main's release binary on a small project (kept in `probe/` beside this note).

## In plain words

**The problem.** A cost proof about a `Set` or `Map` has to say what one
comparison of two keys costs. For `Int` keys that cost has a name,
`Int.compare.time`. For a record with a derived order (`Coords`, any
`type T = { … }` used as a key) the comparison is a function the compiler
generates, and source has no way to write its name. So each proof copies the
generated function's cost by hand into a `def` (`coordsCompareCost` in
`Aoc.Common.Proofs.PlaneCost`, `spotCost` in docs/syntax.md), and relies on
the copy happening to compute to the same thing. Every new record key needs
its own copy, and a copy that drifts (the record gains a field) fails far
from the cause.

**The change (recommended).** One new spelling, `Ord.compare.cost`: "what
one `compare` costs for this key type", worked out by the elaborator from
whichever instance the type has (derived, std's, or hand-written). It is the
very term the time derivation already passes to `Set.contains.time`, so
nothing needs to "agree by computing".

**What it should do.** Day 3's `coordsCompareCost` def (5 lines plus an 8-line
comment explaining the trick) goes; `lookupAtMost` reads
`Set.contains.time trees key Ord.compare.cost ≤ …`. The same spelling
replaces today's long form for pair and list keys (`p q =>
Pair.compareWith.time Int.compare Int.compare p q Int.compare.time
Int.compare.time`). The bound lemma (`≤ 11`) stays hand-written, about five
lines per key type; generating it is a possible later stage, not recommended
now. (Line counts measured from the current files; nothing else measured.)

## What happens today

### What `deriving Ord` generates

`crates/elab/src/derive_ord.rs` (module doc) generates source, elaborated
like any definition:

- `T.%compare`, the comparison. For a record (one constructor) both values
  are matched and the fields compared in order:
  `Ordering.andThen (Ord.compare a0 b0) (Ord.compare a1 b1)`. With two or
  more constructors: `T.%tag`s compared first, then `T.%fields`.
- `T.%equal`, `T.%flip`, `T.%trans`, the three laws.
- `instance T.%instOrd := Ord.fromCompare T.%compare T.%equal T.%flip T.%trans`,
  with `[auto ord: Ord a]` for each type parameter the fields use.

### How the times are named

`crates/elab/src/time.rs`: a definition's time function is in scope under
its key plus `.time` (`time_key`), made on demand. So the derived
comparison's time is `T.%compare.time`. Three rules of the derivation matter
here:

- A name containing `.%` is a helper: part of its caller's call, so its time
  has no `1 +` (`reference.rs` line 194 has the same rule for the counter).
- A method call `Ord.compare [k] ord x y` costs 1 plus the dictionary's
  field's cost on `x y`. Where the dictionary is a parameter, that cost is a
  cost parameter (`compareTime`); where it is a known instance,
  `Walk::method_cost` unfolds the instance to its record
  (`known_dictionary`, through `Ord.fromCompare`) and takes the field's cost:
  for `Coords`, `x y => Coords.%compare.time x y`.
- A caller passes that same term for a callee's method cost parameter. So
  `has.time set at` (for `def has (set: Set Spot) (at: Spot) := at ∈ set`)
  contains `Set.contains.time set at (x y => Spot.%compare.time x y)`.

For `Coords`, `Coords.%compare.time a b` computes to
`Int.compare.time a.x b.x + Int.compare.time a.y b.y + Ordering.andThen.time
(…) (…) + 2`: the 2 is the two `Ord.compare` method calls on the fields.
That is `coordsCompareCost`'s body, which is why the copy works.

### Why source can't reach it

- `%` isn't a name character: `Spot.%compare.time a b` is `E-PARSE`
  ("expected a field name after `.`"). Probed.
- There is no `Spot.compare`: `a.compare b` on a record with a derived order
  is `E-UNKNOWN-FIELD`, and `Spot.compare.time` is `E-UNKNOWN-NAME`. Probed.
- `Ord.compare.time a b` exists, but it is the method's time with the cost
  still a parameter: its type is `(Spot → Spot → Nat) → Nat`, "still waiting
  for `compareTime`". Probed. Naming the instance (`[ord := …]`) doesn't
  help, since the cost is a property of the instance's *term*, not something
  `Ord.compare.time` can read from the dictionary's value.

One route does work today, found by probing: a wrapper.
`def cmp (a b: Spot): Ordering := Ord.compare a b` has `cmp.time`, and
`cmp.time a b = spotCost a b + 2` holds by `byComputing` (1 for `cmp`, 1 for
the method call). But the term `Set.contains.time` is given is the cost
without those 2, so the wrapper only fits as `p q => cmp.time p q - 2`
(this does check, by computing), which is worse than the copy.

## Options

### A. `Ord.compare.cost`: the instance's method cost, by name (recommended)

A new suffix on an interface method: `M.cost` is what one call of the
instance's field costs, without the 1 for the method call itself. Its type
is the method's with `Nat` for the result (`a → a → Nat`); `a` and its
instance are found as for `Ord.compare` itself, usually from the expected
type. The elaborator resolves the instance and produces what
`Walk::method_cost` produces for that dictionary. Where the instance is a
parameter (inside `∀ [auto ord: Ord k]`), it is `E-NO-TIME` with a note to
take `compareTime` as a parameter, as std's lemmas do.

- **A proof about `Set (Coords f)`:**

  ```
  theorem Coords.compareCostAtMost ∀ (coords other: Coords f): Ord.compare.cost coords other ≤ 11 :=
    arithmetic [
      Int.compareTimeAtMost coords.x other.x,
      Int.compareTimeAtMost coords.y other.y,
      Std.Ordering.andThenTimeIs (coords.x.compare other.x) (coords.y.compare other.y)
    ]

  theorem lookupAtMost ∀ (trees: Set Location) (key: Location):
      Set.contains.time trees key Ord.compare.cost ≤ (3 * log2 (trees.size + 1) + 3) * 13 + 7 :=
    Set.containsTimeAtMost trees key _ 11 (other => Coords.compareCostAtMost key other)
  ```

  The bound proof is today's, unchanged (probed in the wrapper form: the same
  three hints prove `cmp.time a b ≤ 13`). `completesSquareTimeIs` stops being
  the place where the copy is checked.
- **Hashed:** nothing new. The spelling elaborates to a term referring to
  `Coords.%compare.time`, an ordinary definition hashed by type and body
  (`crates/core/src/hash.rs`: names are left out). A statement that uses it
  changes hash exactly when the comparison's cost function changes.
- **A record gains a field:** statements stay true as written. The bound
  lemma fails at the lemma, with a goal showing the new field's term; it
  needs one more hint and a new constant. Proofs downstream that carry
  explicit constants (`… * 13 + 7`) need the new numbers.
- **Reach:** every known instance, not only derived ones: `(Int, Int)`,
  `List Nat`, a hand-written `Ord.fromCompare`, a record with a type
  parameter at a known type. Same for other interfaces' methods if a cost
  proof ever needs them.
- **Cost:** a suffix whose type isn't that of an ordinary definition (it
  can't be one: the cost isn't a function of the dictionary's value), so it
  is elaborator-only, like `.time` itself.

### B. Give the derived comparison a source name, `Coords.compare`

Deriving publishes `T.compare` instead of `T.%compare`. Then
`Coords.compare.time` exists by today's machinery, and `a.compare b` works
on records as it does on `Int`.

- **A proof:** as in A with `Coords.compare.time` for `Ord.compare.cost`.
- **Hashed:** nothing new. But it is no longer a helper, so every derived
  comparison counts one call more; exact counts in existing cost theorems
  shift (the counter follows, by the same `.%` rule). Arguably more honest:
  it is a real call through the dictionary.
- **A record gains a field:** as A.
- **Against it:** covers derived types only (pairs and lists keep the long
  form); a program's own `T.compare` would clash with the generated one and
  needs a rule; a type with parameters takes its fields' costs as extra
  arguments (`Box.compare.time a b Int.compare.time`), which A fills in.
  `a.compare b` for records may be worth having on its own merits, but as
  ordinary sugar for `Ord.compare`, separately (finding 2).

### C. Deriving also generates `T.compareTimeAtMost`

On top of A or B: the five-line bound lemma is generated, its constant
summed from the fields' bounds.

- **A proof:** the lemma above isn't written; `lookupAtMost` cites the
  generated one.
- **Hashed:** a new theorem per derived type (or per type that asks for it,
  if made on demand as time functions are), its statement's constant
  included. That constant becomes something programs depend on that no
  source line states.
- **A record gains a field:** the constant changes silently; downstream
  proofs with explicit constants fail anyway, now with no failing lemma at
  the type to point at the cause.
- **Needs:** a registry of each field type's comparison bound
  (`Int.compareTimeAtMost` is 4, `Nat.compareTimeAtMost` 3), by attribute or
  naming convention, and a decision for fields with no constant bound
  (`List`, `Text`): no lemma, or one with hypotheses. That is a design of
  its own, to save about five lines per key type.

### D. A std lemma for derived record comparison

Not possible as stated: a derived comparison is generated per type (a chain
of `Ordering.andThen`), not an instance of one std function a lemma could be
about. Making it one (compare the fields as nested pairs through
`Pair.compareWith`) would build pairs at run time on every comparison. The
std lemmas that can exist already do (`Ordering.andThenTimeIs`,
`Int.compareTimeAtMost`), and `arithmetic` with them is the bound proof in
A. It doesn't address the name.

## Recommendation

Do A. It removes the hand copy, is the term the derivation itself uses,
covers every key type with one spelling, and adds nothing to hash. Leave the
bound lemma hand-written; look at C again only if the count of record-key
bound lemmas grows (today: one, `coordsCompareCostAtMost`; day 1 and day 2's
cost files use std keys). Don't do B for this purpose.

## Decisions for Matt

**D3938: add `Ord.compare.cost` (a method's `.cost`: what the instance's
comparison costs) as the way source names it? [rec: yes]**
The problem: a cost proof with a record key can't name the comparison's
cost, so it copies it by hand. The change: `M.cost` on an interface method,
resolved to the instance's cost by the elaborator. What it should do: remove
the copy in `PlaneCost.sw` and the `spotCost` trick in docs/syntax.md, and
replace the long form for pair and list keys. The alternative spelling is
option B, `Coords.compare.time`, for derived types only. The word `cost`
matches std's lemma parameters' wording ("a bound on the comparison's
cost"); `Ord.compare.fieldTime` or `Ord.compareTime` are other candidates.

No other question is Matt's yet. C's would be (generated lemma names and a
bound registry are user-visible), if it is ever proposed.

## Stages

| Stage | What | Model | Estimate |
|---|---|---|---|
| 1 | `M.cost` in the elaborator: resolve where `f.time` is resolved (`dot.rs` near line 840, `time.rs` `make_time_named`), call `method_cost` on the resolved dictionary outside a member's walk (today it reads `self.m` for the parameter case only), make the time functions it reaches, `E-NO-TIME` for a parameter instance. Tests: a record key, a pair key, a parameter instance refused, one hash snapshot. Docs: `docs/syntax.md` "Time functions" and "Declared times", the guide's cost page. | Opus (generates kernel terms; Opus review per D2364) | 35 min |
| 2 | Use it: `PlaneCost.sw` (drop `coordsCompareCost`, restate the bound), day 3's `Cost.sw`, the `spotCost` example in docs/syntax.md, std `Ord/Time.sw`'s pair and list forms where shorter. Check the one day and the one std file. | Sonnet | 15 min |
| 3 (only if wanted later) | Option C as a proposal note first. | Fable paper lane | 20 min |

## Findings

1. **A wrapper names the cost today** (`def cmp (a b: Spot) := Ord.compare a
   b`; `cmp.time a b = spotCost a b + 2` by `byComputing`), but not in the
   form `Set.contains.time` takes. Not worth documenting if A is done.
2. **`a.compare b` doesn't work on a record with a derived `Ord`**
   (`E-UNKNOWN-FIELD`, "its fields are `x`, `y`"), though `x.compare y`
   works on `Int` and `Nat`, where `compare` is a named function. A newcomer
   would expect it. Candidate ticket: dot-call falls back to an interface
   method the type has an instance for, or the note says `Ord.compare a b`.
3. **docs/syntax.md, "Declared times"** describes the hand-copy trick as the
   way to do it; stage 2 replaces that paragraph.
4. **The pair key's cost has instance-building calls in it**: a wrapper over
   `Ord.compare` at `(Int, Int)` computes to the two `Int` comparisons plus
   `andThen` plus 8, where the record's is plus 4 (wrapper form). Expected
   by the rules (`Pair.instOrd` is a counted call), noted only because a
   record key is measurably cheaper than a pair key in these counts.
5. **`p q => cmp.time p q - 2` is accepted by `byComputing`** as equal to
   the derived cost: truncated subtraction of a literal from a sum ending in
   a literal normalises. Not a bug as far as I can tell; surprising enough
   to mention.

## Not done

- No look at the playground or LSP (hover on `.cost`); stage 1 should check
  hover shows something sensible.
- Didn't count record keys across all of `aoc/` (a whole-project job); the
  "one bound lemma today" figure is from a grep for `compareTimeAtMost` and
  `CompareCost` under `aoc/src`.
- Didn't probe a record with a type parameter (my probe had a syntax error
  in the type's parameter and I didn't rerun it); the claim that A fills in
  its field costs follows from `method_cost`'s code, not a probe.

## Working friction

- The brief's premise "source can't name it" is true for the term needed,
  but a wrapper def does expose the cost (finding 1); about 3 minutes went
  on establishing which of the two was the case. Nothing to fix.
- The probe crib doesn't say how to write a type with a parameter
  (`type Box a = …` is `E-PARSE`, "needs its type, in brackets"). One line
  in the crib (`type Box (a: Type) = { v: a }`) would have saved a probe
  round, about 1 minute.
- Otherwise none.
