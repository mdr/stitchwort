--| What the puzzle describes: the text that starts with the seed, where step N adds the N
--| letters from position N - 1 on, reversed.

namespace Aoc.Year2026.Day08.Proofs
import Aoc.Year2026.Day08 (..)
import Std (Char, Nat, Stream)

--| How long the text is after a number of steps: step N adds N letters.
def Seed.lengthAfter (seed: Seed) (steps: Nat): Nat := match steps with
  | Zero => seed.letters.length
  | Succ before => seed.lengthAfter before + Succ before

--| `text` is the seed extended forever: it starts with the seed, and the letters step N adds
--| are the N letters from position N - 1, reversed.
type Extends (seed: Seed) (text: Stream Char): Prop = {
  starts: text.take seed.letters.length = seed.letters,
  copies: ∀ (step: Nat) => 1 ≤ step
    → text.slice (seed.lengthAfter (step - 1)) (seed.lengthAfter step) = (text.slice (step - 1) (2 * step - 1)).reverse
}
