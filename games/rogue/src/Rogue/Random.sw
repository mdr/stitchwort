--| Randomness: the game's generator over std's `State`, the seed being the
--| state, and `Dice`, the pure rolls one turn makes from one random number.

namespace Rogue

--| One step of a linear congruential generator (the constants of the C
--| standard's example `rand`), modulo 2^31.
--
-- Opaque, so that checking doesn't compute it on an unknown seed: `seed *
-- 1103515245 + 12345` computes to `12345 + seed * 1103515245` (`+` computes on
-- both sides), and `%` would count that 12345 down while checking.
opaque def lcg (seed: Nat): Nat := (seed * 1103515245 + 12345) % 2147483648

--| The next number, the top 15 bits of the generator's next state, which are
--| the well-mixed ones; the state moves on.
def next (): {Std.State Nat} Nat := Std.State.update (seed =>
  let following := lcg seed
  MkPair (following / 65536) following)

--| Runs `prog` with the generator started at `seed`.
def withSeed (seed: Nat) (prog: () → {Std.State Nat | e} a): {e} a := Std.State.eval seed prog

--| The rolls of one turn, all made from one random number, so that a turn
--| performs `Random` exactly once (see Proofs/Step.sw for why that helps).
type Dice = { seed: Nat }

--| Roll number `index` of the turn: a number from 0 up to `most`.
--
-- Opaque, as
-- `lcg` is.
opaque def Dice.upTo (dice: Dice) (index most: Nat): Nat := (lcg (lcg (dice.seed + index * 7919)) / 65536) % (most + 1)

--| A number from 0 up to `most`, drawn from the generator.
def roll (most: Nat): {Std.State Nat} Nat := next() % Succ most

--| Roll number `index`: 1 in `chances`.
def Dice.chance (dice: Dice) (index chances: Nat): Bool := dice.upTo index (chances - 1) == 0
