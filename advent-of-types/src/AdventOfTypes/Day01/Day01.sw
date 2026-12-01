--| Advent of Types, day 1: a pair whose second half is one of two things
--| is one of two pairs.
namespace AdventOfTypes.Day01
import Std (Eq, Quot, id)

--| One of two things: a `Left a` or a `Right b`.
type Either (a b: Type) = | Left (value: a) | Right (value: b)

--| Pair the first half with whichever the second half holds.
def distribute: (a, Either b c) → Either (a, b) (a, c)
  | (x, Left y) => Left (x, y)
  | (x, Right z) => Right (x, z)

--| Take the shared first half back out.
def factor: Either (a, b) (a, c) → (a, Either b c)
  | Left (x, y) => (x, Left y)
  | Right (x, z) => (x, Right z)

--| Factoring after distributing gives back the pair.
theorem factorDistribute ∀ (p: (a, Either b c)): factor (distribute p) = p := match p with
  | (_, Left _) => byComputing
  | (_, Right _) => byComputing

--| Distributing after factoring gives back the choice.
theorem distributeFactor ∀ (e: Either (a, b) (a, c)): distribute (factor e) = e := match e with
  | Left (_, _) => byComputing
  | Right (_, _) => byComputing

--| Factoring after distributing is the identity function.
theorem factorAfterDistribute: ((p: (a, Either b c)) => factor (distribute p)) = id :=
  Quot.funext _ _ _ _ factorDistribute

--| Distributing after factoring is the identity function.
theorem distributeAfterFactor: ((e: Either (a, b) (a, c)) => distribute (factor e)) = id :=
  Quot.funext _ _ _ _ distributeFactor
