--| `Random`: a pure pseudo-random generator. The state is a `Nat` below 2^64;
--| each step gives a number and the next state, so a program is replayable
--| from its seed. Get a seed from `IO.randomSeed ()` (fresh each run; 0 under
--| `IO.simulate`), or pass any number in a test.
--|
--|   import Std (IO, Random)
--|
--|   def main (): {IO} () :=
--|     let (roll, _) := Random.between (IO.randomSeed ()) 1 6
--|     IO.print "You rolled ${roll}."
--|
--| To avoid passing the seed by hand, the draws also come as functions in the
--| `{State Nat}` row, the seed being the state ([`State`]): `Random.draw`,
--| `Random.drawBelow`, `Random.drawBetween` and `Random.drawChance`, run by
--| `Random.run` from a seed.
--|
--|   import Std (Random, State)
--|
--|   def twoRolls: () → {State Nat} (Nat, Nat) :=
--|     () => (Random.drawBetween 1 6, Random.drawBetween 1 6)
--|
--|   def rolled (seed: Nat): (Nat, Nat) := Random.eval seed twoRolls
--|
--| These are the pure functions below, with the seed read and written
--| around each call, so the lemmas `Random.drawRun` and the like say that a
--| stateful draw is the pure one. They are functions rather than a `Random`
--| ability of their own because the ability would be `State Nat` under
--| another name: one handler fewer to write, and every `State` law (and
--| `State.runThen`) applies to them as it stands. A program that needs
--| another number state beside the seed can't use this row, as `State`
--| holds one state of a type; it passes the seed by hand.
--|
--| The generator is SplitMix64 (Steele, Lea and Flood; Vigna's public-domain C
--| version: https://prng.di.unimi.it/splitmix64.c). The 64-bit wraparound of
--| the C code is done with `% 2^64`, and its xor and shift with arithmetic.
--| It is not for cryptography.

--| 2^64, the size of the state.
def Random.modulus: Nat := 18446744073709551616

--| Exclusive or of the lowest `bits` bits of two numbers, one bit at a time.
def Random.xorBits: (fuel: Nat) → (x: Nat) → (y: Nat) → Nat
  | Zero, _, _ => 0
  | Succ n, a, b => (a % 2 + b % 2) % 2 + 2 * Random.xorBits n (a / 2) (b / 2)

--| Exclusive or of two numbers below 2^64.
def Random.xor64 (a b: Nat): Nat := Random.xorBits 64 a b

--| One SplitMix64 step: the output for `state`, and the next state.
def Random.next (state: Nat): Pair Nat Nat :=
  let following := (state + 11400714819323198485) % Random.modulus
  let z1 := (Random.xor64 following (following / 1073741824) * 13787848793156543929) % Random.modulus
  let z2 := (Random.xor64 z1 (z1 / 134217728) * 10723151780598845931) % Random.modulus
  MkPair (Random.xor64 z2 (z2 / 2147483648)) following

--| A number from 0 up to but not including `bound`, and the next state. A
--| `bound` of 0 gives 0. Taking the remainder of 64 bits favours small numbers
--| by a part in 2^64 / bound: nothing for a game's purposes.
def Random.below (state bound: Nat): Pair Nat Nat :=
  let (output, following) := Random.next state
  MkPair (if bound == 0 then 0 else output % Succ (bound - 1)) following

--| A number from `low` to `high`, both included (`low` if `high` is smaller),
--| and the next state.
def Random.between (state low high: Nat): Pair Nat Nat :=
  let (offset, following) := Random.below state (high + 1 - low)
  MkPair (low + offset) following

--| Whether a 1-in-`chances` event happens, and the next state.
def Random.chance (state chances: Nat): Pair Bool Nat :=
  let (roll, following) := Random.below state chances
  MkPair (roll == 0) following

--| The next number, from the seed the computation holds; the seed moves on.
def Random.draw (): {State Nat} Nat := State.update Random.next

--| A number from 0 up to but not including `bound` ([`Random.below`]), from the
--| seed the computation holds.
def Random.drawBelow (bound: Nat): {State Nat} Nat := State.update (seed => Random.below seed bound)

--| A number from `low` to `high`, both included ([`Random.between`]), from the
--| seed the computation holds.
def Random.drawBetween (low high: Nat): {State Nat} Nat := State.update (seed => Random.between seed low high)

--| Whether a 1-in-`chances` event happens ([`Random.chance`]), from the seed the
--| computation holds.
def Random.drawChance (chances: Nat): {State Nat} Bool := State.update (seed => Random.chance seed chances)

--| Runs `prog` from `seed`: the final seed and the result, in that order, as
--| [`State.run`] gives them. The same seed always gives the same draws.
def Random.run (seed: Nat) (prog: () → {State Nat | e} a): {e} Pair Nat a := State.run seed prog

--| Only the result of [`Random.run`].
def Random.eval (seed: Nat) (prog: () → {State Nat | e} a): {e} a := State.eval seed prog

--| `draw` is `next` on the seed: the seed afterwards, then the number.
theorem Random.drawRun ∀ (seed: Nat):
    Random.run seed (() => Random.draw ()) = ((Random.next seed).snd, (Random.next seed).fst) :=
  byComputing

--| `drawBelow` is `below` on the seed.
theorem Random.drawBelowRun ∀ (seed bound: Nat):
    Random.run seed (() => Random.drawBelow bound) = ((Random.below seed bound).snd, (Random.below seed bound).fst) :=
  byComputing

--| `drawBetween` is `between` on the seed.
theorem Random.drawBetweenRun ∀ (seed low high: Nat):
    Random.run seed (() => Random.drawBetween low high)
      = ((Random.between seed low high).snd, (Random.between seed low high).fst) :=
  byComputing

--| `drawChance` is `chance` on the seed.
theorem Random.drawChanceRun ∀ (seed chances: Nat):
    Random.run seed (() => Random.drawChance chances)
      = ((Random.chance seed chances).snd, (Random.chance seed chances).fst) :=
  byComputing

--| Two draws in a row are the pure steps in a row: the second starts from the
--| seed the first left.
theorem Random.drawTwice ∀ (seed: Nat):
    Random.eval seed (() => (Random.draw (), Random.draw ()))
      = ((Random.next seed).fst, (Random.next (Random.next seed).snd).fst) :=
  byComputing

--| The first outputs, as published for the reference implementation: the tests of
--| `rand_xoshiro` seed with 1477776061723855037
--| (https://github.com/rust-random/rngs/blob/master/rand_xoshiro/src/splitmix64.rs).
test "Random.next: reference outputs" :=
  let (a, s1) := Random.next 1477776061723855037
  let (b, s2) := Random.next s1
  let (c, s3) := Random.next s2
  let (d, s4) := Random.next s3
  let (e, s5) := Random.next s4
  a == 1985237415132408290
    ∧ b == 2979275885539914483
    ∧ c == 13511426838097143398
    ∧ d == 8488337342461049707
    ∧ e == 15141737807933549159

--| Seed 0, from the same C code (checked against an independent run of it).
test "Random.next: seed 0" := (Random.next 0).fst == 16294208416658607535
test "Random.next: state moves by the golden gamma" := (Random.next 0).snd == 11400714819323198485
test "Random.xor64" := Random.xor64 12 10 == 6 ∧ Random.xor64 0 18446744073709551615 == 18446744073709551615
test "Random.below: bound 0" := (Random.below 5 0).fst == 0
test "Random.below: in range" := (Random.below 5 10).fst < 10
test "Random.between: in range" :=
  let (n, _) := Random.between 7 3 5
  3 <= n <= 5
test "Random.between: one value" := (Random.between 7 4 4).fst == 4
test "Random.chance: 1 in 1" := (Random.chance 3 1).fst

test "Random.draw: the same seed gives the same draws" :=
  let draws := () => [Random.draw (), Random.drawBelow 100, Random.drawBetween 1 6]
  Random.run 42 draws == Random.run 42 draws
test "Random.draw: the draws are the pure steps" :=
  let (a, s1) := Random.next 42
  let (b, s2) := Random.below s1 100
  let (c, s3) := Random.between s2 1 6
  Random.run 42 (() => [Random.draw (), Random.drawBelow 100, Random.drawBetween 1 6]) == (s3, [a, b, c])
test "Random.draw: different seeds differ" :=
  Random.eval 1 (() => Random.draw ()) != Random.eval 2 (() => Random.draw ())
test "Random.drawBetween: in range" :=
  Random.eval 7 (() => 0 ..< 50 |> .map (_ => Random.drawBetween 3 5)) |> .all (n => 3 <= n <= 5)
test "Random.drawChance: 1 in 1" := Random.eval 3 (() => Random.drawChance 1)
test "Random.run: the final seed is where the draws left it" :=
  (Random.run 0 (() => (Random.draw (); Random.draw ()))).fst == (Random.next (Random.next 0).snd).snd
