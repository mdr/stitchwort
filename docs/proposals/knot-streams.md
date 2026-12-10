# Proposal: streams defined in terms of themselves ("knots")

**Status:** draft 1, 10 December 2026. Ticket SW-6464 (Fable, paper). The
fourth stream note, after [streams.md](streams.md) (SW-4962),
[streams-one-type.md](streams-one-type.md) (SW-4988) and
[streams-head-tail.md](streams-head-tail.md) (SW-4993). A design note only:
nothing in the compiler or std changes. Three decisions for Matt in
[§8](#8-decisions-for-matt) (D4031 to D4033). Written against `main` at
`6a8f85195`; the probe, [streams/src/Probe/Knot.sw](streams/src/Probe/Knot.sw),
was checked and run with a copy of the main checkout's release binary
(`check Probe.Knot`; `test Probe.Knot`: 7 tests pass).

## 0. Summary

**The question (Matt, 10 Dec):** "How could Stitchwort let you write a
Haskell-like 'knot' definition of an infinite stream, one defined in terms
of itself? … Is co-induction the only way that we could write a
Haskell-like knot like that? Or is there a way to sort of get something
close to it without needing co-induction?"

**The answer: coinduction is not needed, and would not get this knot
anyway.** A knot is a definition by recursion on the position: the value
at position p may read the stream's own values at positions before p.
That is ordinary well-founded recursion, which the kernel already checks.
Three things were built and checked today, with no kernel change and no
axiom beyond the `Quot.sound` that every stream law already uses:

1. **`fromEarlier`:** a stream from a rule that, for each position, gets a
   reader of the earlier values. Day 8's stream is six lines with it, reads
   position 10^14 at once, and agrees with the list built part by part
   (tested on 300 letters).
2. **`fix`, the knot itself:** `fix start f` is the stream `f` gives when
   handed that same stream. Haskell's
   `fibs = 0 : 1 : zipWith (+) fibs (tail fibs)` becomes a definition plus
   a proved equation with the same right-hand side:

   ```
   def fibsKnot: Stream Nat := fix 0 fibStep
   theorem fibsKnotIs: fibsKnot = Stream.cons 0 (Stream.cons 1 (fibsKnot.zipWith fibsKnot.tail (x y => x + y)))
   ```

   The equation holds whenever `f` reads only earlier values
   (`ReadsEarlier f`, a short proof for `fibs`), and then the knot is
   the *only* stream satisfying it (`fixUnique`).
3. **Day 8's knot as Haskell writes it** runs as written
   (`knotted seed`, 40 letters tested equal to the fast stream). With a
   one-letter seed, where Haskell prints `<<loop>>`, the stream is still
   defined and the letter that reads itself shows as `?`: the definition
   is total always, and the knot equation is a theorem where the reads are
   proved earlier.

**What no system gives for free** is day 8's proof obligation: "part n
only copies letters that already exist" is true exactly when the seed has
two letters or more, and is a fact about triangular numbers (`3k ≤ k² +
2`). Rocq, Agda and Idris reject the definition outright; sized and
guarded types cannot express it; Haskell and Scala accept it unchecked and
fail at run time on a short seed. In Stitchwort it would be one lemma the
user writes, the same mathematics as today's `sourceBelow`.

**What no list-like stream gives** is position 10^14. Every system whose
stream is a chain of cells (Haskell, Scala, and coinductive types in Rocq,
Agda and Idris) reaches position p in p steps. Only a function of the
position gets there, and only with the user's closed form (`sourceOf`,
with its square root). So the end state for day 8 has both: the knot as
the *specification*, the position rule as the *program*, and `fixUnique`
as the bridge between them.

**Recommendation.** Add the two combinators and their theorems to std
(D4031). Let a `def` of stream type refer to itself, as sugar for `fix`
with the obligation found automatically for the common shapes (D4032),
after the combinators have been used by hand on day 8. Keep the
knot-as-written as a specification that runs slowly, with a pure
remembered table for walks, rather than adding a trusted lazy runtime
(D4033). D3771 (no coinductive types in the kernel) stands; this note
found nothing that reopens it.

## 1. The problem

AoC 2026 day 8 builds an endless text: start with a seed, then part n
appends n letters copied from the text so far, starting at letter n,
reversed. In Haskell the whole text is one line that mentions itself:

```haskell
s = seed ++ concat [reverse (take n (drop (n - 1) s)) | n <- [1 ..]]
```

Stitchwort refuses a definition like that (`E-TERMINATION`: "`s` has no
parameters, so nothing can get smaller"; streams.md §1.2). Day 8
([Day08.sw](../../aoc/src/Aoc/Year2026/Day08/Day08.sw)) instead writes a
function of the position, `Seed.letterAt`, by `decreasing position`, with
`sourceBelow` proving each read is earlier. That is correct and fast, and
`Stream.ofBase (Stream.Base.fromFn seed.letterAt)` makes a stream of it,
but it doesn't read like the knot, and nothing in std says "a stream
defined from its own earlier values".

Two different things are being asked for, and they come apart:

- **Reading like the knot:** the definition mentions the stream itself.
- **Running like day 8 part 2:** position 10^14 in a few steps.

The Haskell line has the first and not the second (reaching letter 10^14
of a list walks 10^14 cells). `letterAt` has the second and not the first.

## 2. What was built today

All in [Knot.sw](streams/src/Probe/Knot.sw) (227 lines, on std's `Stream`).

### 2.1 `fromEarlier`: the rule reads earlier values

```
def fromEarlier (rule: (p: Nat) → ((q: Nat) → q < p → a) → a): Stream a

theorem fromEarlierAt ∀ (rule: …) (p: Nat):
    (fromEarlier rule).at p = rule p (q below => (fromEarlier rule).at q)
```

The rule for position `p` gets `earlier`, and `earlier q proof` is the
stream's value at `q`, given a proof that `q < p`. The theorem is the
defining equation: the reader really is the stream itself. Inside it is
recursion on a fuel one above the position (`decreasing` refuses a
recursive call under a lambda, so it is written by hand, 4 lines); the
equation's proof is that the fuel doesn't matter (10 lines).

Day 8 with it:

```
def Seed.stream (seed: Seed): Stream Char := fromEarlier (position earlier =>
  if inside: position < seed.letters.length then seed.letters.getLt position
  else
    earlier
      (sourceOf seed.letters.length position)
      (sourceBelow seed.letters.length position seed.long (arithmetic [inside])))

test "day 8 far" := ab.stream.at 100000000000000 == 'a'
```

`sourceOf` and `sourceBelow` are day 8's own, unchanged. The proof that
the read is earlier sits at the read, where today it sits in `letterAt`.
Compared with `letterAt` this is a rewording, not a saving: the gain is
that the result *is* a stream whose rule visibly reads the stream.

Fibonacci the same way: `fromEarlier (p earlier => if small: p < 2 then p
else earlier (p - 1) … + earlier (p - 2) …)`, both proofs `arithmetic
[small]`.

### 2.2 `fix`: the knot, and when it is one

```
def fix (start: a) (f: Stream a → Stream a): Stream a :=
  fromEarlier (p earlier => (f (Stream.fromFn (q => if below: q < p then earlier q below else start))).at p)

def ReadsEarlier (f: Stream a → Stream a): Prop :=
  ∀ (s t: Stream a) (p: Nat) => (∀ (q: Nat) => q < p → s.at q = t.at q) → (f s).at p = (f t).at p

theorem fixIs ∀ (start: a) (f: Stream a → Stream a) (causal: ReadsEarlier f): fix start f = f (fix start f)
theorem fixUnique ∀ (start: a) (f: …) (causal: ReadsEarlier f) (s: Stream a) (same: s = f s): s = fix start f
```

To work out position `p`, `f` is handed a stream that holds the knot's own
values before `p` and `start` from `p` on. So `fix` is defined for *every*
`f`, with no proof. `ReadsEarlier f` says `f`'s result at each position
depends only on its argument's earlier positions; given that, the padding
is never seen, `fix start f` equals `f` of itself (a real `=`, so `rewrite`
can unfold the knot), and it is the only stream that does. `start` is
needed because some value of the element type has to exist before the
first one is computed; by `fixUnique` it never shows when the reads are
earlier.

This is the textbook idea behind guarded recursion (a function that looks
only at the past has exactly one fixed point), stated as a property of an
ordinary function and proved, instead of built into the types.

`fibs` as Haskell writes it:

```
def fibStep (s: Stream Nat): Stream Nat := Stream.cons 0 (Stream.cons 1 (s.zipWith s.tail (x y => x + y)))

theorem fibStepReadsEarlier: ReadsEarlier fibStep := s t p same =>
  match p with
    | Zero => byComputing
    | Succ Zero => byComputing
    | Succ (Succ k) =>
      rewrite Stream.zipWithAt s s.tail (x y => x + y) k, Stream.zipWithAt t t.tail (x y => x + y) k,
        Stream.tailAt s k, Stream.tailAt t k, same k (arithmetic []), same (Succ k) (arithmetic [])
```

### 2.3 Day 8's knot as written

```
def dayStep (seed: List Char) (s: Stream Char): Stream Char :=
  prepend seed (joined '?' (n => (s.drop n).take (n + 1) |> .reverse))

def knotted (seed: List Char): Stream Char := fix '?' (dayStep seed)

test "day 8 as the knot" := knotted ab.letters |> .take 40 == ab.stream.take 40
test "one letter" := Text.fromList ((knotted ['a']).take 6) == "aa?a?a"
```

`prepend` (a list, then a stream) and `joined` (lists end to end) are two
small functions std's `Stream` lacks; the probe has them (12 lines).
`dayStep` is the Haskell line with `s` as a parameter. Both tests pass.
The second is the one-letter seed: part 2 reads its own letter 3, Haskell
gives `<<loop>>`, and here the stream has `?` at exactly the positions
that read themselves.

**Not proved today:** `ReadsEarlier (dayStep seed)` for a seed of two or
more letters, and from it `seed.stream = knotted seed.letters` by
`fixUnique`. That is the real content of day 8 (which part a position
falls in, and that its source lies before it); estimated 40 to 60 lines,
since `joined` needs a lemma placing part n at offset n(n-1)/2.

### 2.4 Run time, measured

Single runs of `stitchwort test`, wall clock, on a machine with other
lanes running; the first 0.3 s or so is start-up.

| What | Time |
|---|---|
| `ab.stream.at 100000000000000` (`fromEarlier`, day 8's rule) | 0.3 s (whole test run, 7 tests) |
| `ab.stream.take 20000` | 0.6 s |
| `fibs.at 30`, `fibs.at 33` (`fromEarlier`, two reads per position) | 0.5 s, 1.3 s: doubling every step or two, as naive Fibonacci does |
| `(knotted ab.letters).at 300`, `.at 1200` (the knot as written) | 1.5 s, 24 s |

So there are three speeds:

1. **A position rule that reads few earlier values** (day 8) is as fast as
   the recursion it is: no walk, any position.
2. **A rule that reads several earlier values** (`fibs`) recomputes them:
   nothing is remembered between reads. The fix is a remembered table for
   *walks* (`take`, `fold`, head/tail loops): std's `Stream.Base` already
   pairs `at` with a `walk` and a proof they agree, and `fromEarlier`'s
   walk can fill a table in order and hand the rule a table lookup. Pure
   code with a proof, no native. Not built today; estimated 30 minutes of a
   lane, the proof being that the table holds `at`'s values.
3. **The knot as written** rebuilds `f`'s result for every position.
   Good as a specification and for tests; not for running far.

## 3. The claims this note was asked to check

**(1) "D3771 (no coinductive types in the kernel) stands; main costs:
equality only by a second axiom, soundness risk." Confirmed.** streams.md
§4.2 and streams-head-tail.md §3.4 say this, and the second note narrows
the first: the clash with record eta is "a constraint", not a blocker;
equality only by axiom "stands"; the soundness record "stands". Rocq's
manual, read again today (9.1.0): negative coinductive types lose
propositional eta, "It is nonetheless logically consistent to recover it
through an axiom", and equal-everywhere streams are identified by `Axiom
Stream_ext`.

**(2) "Even with kernel coinduction, Rocq-style guardedness would reject
this knot." Confirmed from the rule, not by running Rocq.** The manual:
"each recursive call in the definition must be protected by at least one
constructor, and only by constructors"; its own `filter` fails because the
call is under an `if`. In day 8's line `s` appears under `drop`, `take`,
`reverse`, `concat` and `++`, none a constructor. The same holds for
`fibs` (under `zipWith`; streams.md §3.4). Agda's `--guardedness` and
Idris's checker use the same kind of rule (streams.md §3.1, §3.2).

**(3) "A sound near-equivalent is a std combinator: the rule for value p
may read any earlier value given a proof q < p; well-founded recursion
packaged as a stream, no kernel change." Confirmed by building it**
(§2.1), and taken one step further: `fix` (§2.2) is the knot itself, with
the proof moved from each read to one property of the function.

One correction to the framing: the combinator is not a *near*-equivalent.
With `fixIs` and `fixUnique` the knot equation holds as an equality and
pins the stream down, which is all the Haskell line says. What differs is
run time (§2.4) and who checks productivity (§4).

## 4. The options

"Day 8" below means the Haskell line of §1; "proof" is what the user must
write for it; "10^14" is whether position 10^14 is reachable.

| Option | Day 8 knot as written? | Proof | Equality of streams | Kernel / trust | Run time | 10^14 |
|---|---|---|---|---|---|---|
| **A. `fromEarlier`** (§2.1) | no: a rule by position | each read earlier (`sourceBelow`) | `=`, a theorem (`Quot.sound`) | none | the rule's own recursion | **yes** |
| **B. `fix` / `ReadsEarlier`** (§2.2) | **yes**, as a function of `s` | none to define; `ReadsEarlier` for the equation | `=`, and the knot is unique | none | slow (quadratic or worse) | no; yes through A and `fixUnique` |
| **C. Sugar over B** (§5) | **yes**, as a `def` that names itself | as B; automatic for `fibs`-like shapes | as B | elaborator only | as B | as B |
| **D. Kernel coinduction, guard check** (Rocq, Agda, Idris) | **no**: rejected (§3 (2)) | none possible; rewrite as an unfold with a state | bisimilarity; `=` by a second axiom | large, trusted; worst record elsewhere | one step per tail | no |
| **E. Sized types** (Agda `--sized-types`) | no (§4.2) | sizes in every stream function's type | as D | as D, plus a known inconsistency | as D | no |
| **F. Guarded types** (later modality, clocks) | no (§4.2) | the same lemma, as a bound on a list read | as D, or cubical | a type theory of its own | as D | no |
| **G. Lazy lists, no checks** (Haskell, Scala `LazyList`) | **yes** | none; none possible | none inside the language | gives up totality | linear, remembered | no |
| **H. `{Partial}` general recursion** | yes, as a loop | none; none possible (`E-PARTIAL`) | none | none | linear | no |
| **I. Trusted lazy runtime under B** (§4.4) | as B | as B | as B | native code with hidden state, a subtle contract | linear | no |

### 4.1 A, B, C: the library route

§2 is the evidence. What the user gives up against Haskell: the reads must
be proved earlier before the equation may be used (not before the stream
may be run), and the knot as written is slow. What they gain: the proof
exists, a short seed is a visible `?` and not a hang, and stream equality
is `=`.

**Can the obligation be found automatically?** For the classic knots,
yes; for day 8, no.

- Each stream function has a simple reading bound: `cons` reads one
  position *behind* (its result at p + 1 needs the argument at p), `map`
  and `zipWith` read the same position, `tail` one *ahead*, `drop n` n
  ahead, `prepend xs` `xs.length` behind. Stated as lemmas over a
  generalised property ("the result at p depends on the argument below
  g p"), these compose, and the final goal is `g p ≤ p`. For `fibs`: `zipWith
  s s.tail` needs position p + 1, two `cons`es give p - 1 ≤ p, closed by
  `arithmetic`. So `ones`, `nats`, `fibs` and their relatives would need
  no proof from the user. Not built today; this is the design for §5's
  sugar.
- Day 8's bound depends on *which part* a position falls in: part n
  starts at position seed + n(n-1)/2 and reads up to position 2n - 2. The
  goal is `2n - 2 < seed + n(n-1)/2`, which is quadratic in n, false for a
  one-letter seed at n = 2, and needs `3k ≤ k² + 2` as a hint (day 8's
  `threeBelowSquare`). The calculus can reduce the obligation to that one
  inequality; it cannot prove it. Nor should it: this is the fact that
  makes the puzzle's text well defined.

### 4.2 D, E, F: changing the kernel

**D, coinductive types with a guard check.** §3 (2): the knot is rejected,
so the user would rewrite it as an unfold over a state (the list so far
and the part number: day 8's own part 1). Equality needs a second axiom;
the feature broke type preservation in Rocq ("known to break subject
reduction", manual 9.1.0) and is documented as not to be relied on in
Idris (streams.md §3.2). And a coinductive stream is a chain of cells:
position 10^14 is 10^14 tails. For this question kernel coinduction costs
the most and delivers neither thing asked for.

**E, sized types.** A size in the type says how many values are defined;
`zipWith` keeps the size and `tail` uses one up, so `fibs` type-checks.
Day 8's line reads position 2n - 2 while defining positions around
n(n-1)/2: the size the definition needs is a quadratic function of a
loop counter, and Agda's sizes offer only "one more" and "infinite"
[argued from the manual's description; not run]. Agda lists
`--sized-types` as unsafe, with an open inconsistency (streams.md §3.1,
read 27 Nov).

**F, guarded type theory.** A type former "later" marks data available
one step from now, and a fixed-point operator hands a definition its own
result "later"; Atkey and McBride (ICFP 2013) add clock variables so that
finite observations can be made on the result ("we introduce the concept
of clock variables that index Nakano's guarded recursion", abstract).
Agda has it as `--guarded`, on a manual page marked "This is a stub".
This is `ReadsEarlier` enforced by the type checker: every function's type
says how far ahead it reads. For day 8, "one step" has to mean one part,
not one letter, and the read of letter 2n - 2 from the parts so far is
then a list read that needs a bound: the same inequality again
[argued; no system was run]. What a type discipline adds over §4.1 is that
the easy cases need no lemma library; what it costs is a second kind of
function type through all of std and a new kernel. `ReadsEarlier` as a
proposition gets the same guarantee from the kernel as it stands.

### 4.3 G, H: giving up the check

**Haskell.** A list is lazy and remembered, so the line of §1 runs as
written, in time linear in the letters produced. Nothing checks
productivity: with a one-letter seed GHC's runtime may notice a value
that depends on itself and throw `NonTermination` ("Thrown when the
runtime system detects that the computation is guaranteed not to
terminate", base 4.22.1.0), shown as `<<loop>>`; it may also just hang.
[That the day 8 line behaves this way is the AoC session's report; GHC
was not run for this note.]

**Scala.** Matt's memory is right: `LazyList` is this. The API docs
(3.10.1) define `fibs` in terms of itself, `BigInt(0) #:: BigInt(1) #::
fibs.zip(fibs.tail).map(n => n._1 + n._2)`; "Elements are memoized; that
is, the value of each element is computed at most once"; `#:::` prepends
one lazy list to another. What it gives up, from the same page: "For
infinite sequences, some methods (such as `count`, `sum`, `max` or `min`)
will not terminate"; a definition that reads itself too early throws
`RuntimeException: "LazyList evaluation depends on its own result
(self-reference)"`, described as "often caused by a subtle logic error";
and "if a reference to the head is retained unintentionally, then all
elements will be retained". Day 8 would be `lazy val s: LazyList[Char] =
seed #::: LazyList.from(1).flatMap(n => s.drop(n - 1).take(n).reverse)`
[not run]. So Scala is Haskell's deal with a clearer error: no proofs,
run-time failure on the short seed, linear time, no position 10^14.

**Lean 4.** No coinductive data (streams.md §3.3: Mathlib's `Stream'` is
a function of the position). A knot can be written as a `partial`
definition, which the kernel treats as an opaque constant: "neither
unfolded nor reduced … their equational theory in Lean's logic is simply
very weak" (reference manual 4.36.0). `partial_fixpoint` gives the
unfolding equation, but for functions "whose return type is in certain
monads (e.g. `Option`)", not for a stream. Coinductive *predicates* are in
core; coinductive *types* are not. The provable route in Lean is the one
of §2: well-founded recursion on the position.

**Idris 2.** `ones = 1 :: ones` is accepted through `Inf` (tutorial,
"Infinite data types"); day 8's line is not guarded, so it could only be
a definition outside the total fragment [not checked how Idris reports
it].

**H, Stitchwort's `Partial`.** The line can be written as a general
recursive producer today. It runs, and nothing about it can be proved
(`E-PARTIAL`; streams.md §1.4). `fix` gives what this option was after,
"total only where proved", without leaving the logic: the stream always
exists, and the proof upgrades it from "some stream" to "the knot".

### 4.4 I: laziness as a separate question

Whether a stream's values are remembered is a run-time matter, separate
from how the logic defines it. Three levels:

- **Nothing remembered** (today's `at`): right for day 8's rule.
- **A table for walks, in pure code** (§2.4, item 2): makes
  `fromEarlier` streams linear to walk, with a proof and no trusted code.
- **A lazy runtime that ties the knot** as Haskell does: `fix` would get
  a native that applies `f` once to a stream backed by a growing table.
  That is linear for the knot as written. But it is correct only when
  `f` reads earlier values *and* the runtime evaluates in an order that
  respects it (a function that looks one cell ahead while walking would
  read a slot not yet filled), so the native could differ from the
  definition it is pinned to in ways no proof covers. streams-head-tail.md
  §3.2 already weighed a lazy runtime and chose against. Not recommended
  unless a real program needs a long walk of a knot whose position rule
  nobody can write.

## 5. Surface syntax

The combinator already reads close to the knot, with the stream as a
lambda's parameter:

```
def fibs: Stream Nat := Stream.fix 0 (fibs => Stream.cons 0 (Stream.cons 1 (fibs.zipWith fibs.tail (+))))
```

The sugar would let the definition name itself:

```
def fibs: Stream Nat := Stream.cons 0 (Stream.cons 1 (fibs.zipWith fibs.tail (+)))

def Seed.text (seed: Seed): Stream Char
    productive seed.readsEarlier
:=
  Stream.prepend seed.letters (Stream.joined (n => (seed.text.drop n).take (n + 1) |> .reverse))
```

Design, as the mirror of `decreasing`:

- A `def` whose result type is `Stream a` and whose body mentions the
  definition itself (with the same arguments) is elaborated to `Stream.fix
  start (self => body)`, in place of today's `E-TERMINATION`. Nothing
  reaches the kernel but an ordinary definition, as with `decreasing`.
- The obligation `ReadsEarlier (self => body)` is searched for with the
  reading-bound lemmas of §4.1 and `arithmetic`. Found: the definition
  comes with its equation (`fibs.unfold`), as a `decreasing` definition
  does. Not found: an error that names the read it could not bound ("at
  position p this reads `fibs` at position 2 * p"), and the user gives the
  proof in a `productive` clause.
- The definition is refused without the obligation. The combinator stays
  available for a stream that is wanted even where some reads are not
  earlier (the one-letter seed's `?`).
- `start` comes from the body where the elaborator can see a first value
  (`Stream.cons 0 …`, a non-empty literal prepended), else from the
  clause.
- Both formatters, the guide, `docs/syntax.md` and a feature-tour page
  (this is a striking one: `fibs` as in Haskell, with a proof) come with
  it, as for any syntax.

Open points for the syntax's own short note, if D4032 is yes: the word
(`productive`, `reading`, or reusing `decreasing`); whether mutual knots
(two streams defined from each other) are in scope; whether the same form
should serve `Stream.fromEarlier`-style rules.

## 6. Where position 10^14 fits

No surface form will derive `sourceOf` from the Haskell line: the square
root that finds a position's part is the puzzle's insight. So the end
state for day 8 is three pieces, each saying one thing:

```
-- what the text is (the puzzle's words)
def Seed.text (seed: Seed): Stream Char productive … := Stream.prepend seed.letters (Stream.joined (…))

-- how to read it far out (the insight)
def Seed.stream (seed: Seed): Stream Char := Stream.fromEarlier (position earlier => …)

-- they are the same stream
theorem Seed.streamIsText ∀ (seed: Seed): seed.stream = seed.text := Stream.fixUnique …
```

Part 1 can then run on either, part 2 on `seed.stream`, and the answer is
about the text the puzzle describes, by a theorem. Today day 8 has the
second piece only (as `letterAt`), and its part 1 builds the list a third
way with no theorem linking them.

## 7. Plan

Estimates are agent time. For scale: this note's probe (both combinators,
five theorems, day 8 both ways) took about ten minutes.

| Stage | What | Model | Est. | Needs |
|---|---|---|---|---|
| K1 | std: `Stream.fromEarlier` with `fromEarlierAt`; `Stream.fix`, `Stream.ReadsEarlier`, `fixIs`, `fixUnique`, "the start value doesn't matter"; `Stream.prepend`, `Stream.joined` with their `at` lemmas; `Quot.funextProof` (function extensionality for a function of a proof, which the probe had to prove locally); tests; guide section and `docs/syntax.md` line | Sonnet; orchestrator checks statements (D2436) | 25 min | D4031 |
| K2 | The remembered table: `fromEarlier`'s `walk` fills a table in order, proved to agree with `at`; `fibs.take` measured before and after for the performance log | Opus (the invariant) | 30 min | K1 |
| K3 | Day 8 dogfood: `Seed.text` by `Stream.fix`, `ReadsEarlier` for it, `Seed.streamIsText`; friction notes | Opus (AoC rule, D2427) | 45 min | K1 |
| K4 | Reading-bound lemmas for `cons`, `map`, `zipWith`, `tail`, `drop`, `prepend`, `joined`; `fibs`, `ones`, `nats` proved by them | Sonnet | 25 min | K1 |
| K5 | The sugar: a short syntax note, then the elaboration, the error, both formatters, guide, tour page | Opus (syntax, D2506) | 60 min | D4032, K3, K4 |
| not planned | Kernel coinduction, sized or guarded types (D3771); a lazy runtime for `fix` (D4033) | | | |

## 8. Decisions for Matt

**D4031: add self-defined streams to std as two combinators,
`Stream.fromEarlier` and `Stream.fix`, with no kernel change? [rec: yes]**

- *The problem.* A stream defined in terms of itself, Haskell's `fibs` or
  day 8's text, can't be written; day 8 writes a recursive position
  function and wraps it.
- *The change.* `Stream.fromEarlier`: a rule that reads earlier values,
  each read with a proof it is earlier. `Stream.fix`: the stream a
  function gives when handed that same stream, with the theorems that it
  satisfies its equation and is the only stream that does, whenever the
  function reads only earlier values. Stages K1 to K4, about two hours of
  lane time in all. No kernel change, no new axiom, no trusted code.
- *What it should do.* Day 8's stream in six lines, reading position 10^14
  at once (checked today). `fibs` with Haskell's equation as a proved
  equality (checked today). A knot that reads itself too early is still a
  stream, with a visible placeholder where Haskell hangs (checked today).

**D4032: let a `def` of stream type refer to itself, as sugar for
`Stream.fix`, refused unless its reads are shown earlier? [rec: yes, after
K3 and K4 have used the combinators by hand]**

- *The problem.* With D4031 alone the knot is `Stream.fix 0 (fibs => …)`:
  close, but the definition doesn't name itself, and the user states and
  proves the reading property separately.
- *The change.* `def fibs: Stream Nat := Stream.cons 0 (Stream.cons 1
  (fibs.zipWith fibs.tail (+)))` is accepted. The elaborator turns it into
  `Stream.fix` and looks for the proof itself; where it can't (day 8), the
  user gives it in a `productive` clause, as `decreasing` works for
  recursion. New user-visible syntax and a new error; stage K5, about an
  hour, after a short note settles the word and the details.
- *What it should do.* `ones`, `nats` and `fibs` written exactly as in
  Haskell, with no proof from the user (estimated from the bound
  calculation in §4.1; not built). Day 8's text as the Haskell line plus
  one clause naming a lemma. Rocq, Agda and Idris reject all of `fibs` and
  day 8; Haskell and Scala accept them unchecked.

**D4033: how should a knot run fast? (a) pure code only: a remembered
table for walks, and a fast position rule linked to the knot by a
theorem; (b) also a trusted lazy runtime under `Stream.fix`. [rec: (a)]**

- *The problem.* The knot as written is slow (day 8's: position 300 in
  1.5 s, position 1,200 in 24 s, measured), and a rule that reads several
  earlier values recomputes them (`fibs` at position 33: 1.3 s).
- *The change.* (a): stage K2's table makes walks linear with a proof;
  far positions use a position rule (`Stream.fromEarlier`), proved equal
  to the knot with `fixUnique`. (b) adds native code that applies the
  function once to a table-backed stream, as Haskell does.
- *What it should do.* (a): `fibs.take n` in n steps (estimated), day 8 at
  10^14 at once (measured), nothing new trusted; the knot as written
  stays a specification. (b): the knot as written linear too, at the
  price of runtime code whose agreement with its definition depends on
  evaluation order, which no proof would check.

## 9. What was verified, and what wasn't

- **Checked and run today** (a copy of the main checkout's release
  binary, `STITCHWORT_JOBS=2`): everything in §2. `check Probe.Knot`
  passes; `test Probe.Knot`: 7 tests pass; `stitchwort axioms
  Probe.Knot.fixIs` prints `Quot.sound` only. Timings in §2.4 are single
  runs on a busy machine.
- **Read today:** Rocq reference manual 9.1.0, "Coinductive types and
  corecursive functions" (the guard rule, `filter`, positive and negative
  types, the two axioms); Scala 3.10.1 API, `LazyList` (self-definition,
  memoisation, the self-reference exception, non-terminating methods,
  head retention, `#:::`); Lean language reference 4.36.0, "Recursive
  Definitions" (`partial`, `partial_fixpoint`, coinductive predicates);
  Idris 2 tutorial, "Types and Functions" (`Inf`, `ones`); `base`
  4.22.1.0 `Control.Exception` (`NonTermination`); the Strathclyde
  record of Atkey and McBride, "Productive Coprogramming with Guarded
  Recursion", ICFP 2013 (abstract only); Agda manual (latest),
  the page for the `--guarded` flag ("This is a stub").
- **Taken from the earlier notes, not re-read:** Agda's sized types and
  their status, Agda's and Idris's guard rules, Mathlib's `Stream'`
  (streams.md §3, read 27 Nov at pinned tags).
- **Not checked:** no other system was run. That GHC prints `<<loop>>`
  for the one-letter seed is the AoC session's report. The Scala line in
  §4.3 is written from the API docs. That sized types and guarded types
  cannot express day 8's bound (§4.2) is argued from what their types can
  say, not tested. Idris's handling of an unguarded definition. Atkey and
  McBride's paper beyond its abstract.
- **Designed, not built:** the remembered table (K2), the reading-bound
  lemmas and the automatic search (K4, §5), the sugar (§5),
  `ReadsEarlier` for day 8's knot and `Seed.streamIsText` (§2.3, §6).
  Their estimates are guesses from today's probe.
