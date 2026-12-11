-- Chapter 11: a slow program to profile.
--
--   $ stitchwort run --profile primes.sw

import Std (IO, List)

def isPrime (n: Nat): Bool := n >= 2 && (List.range 2 n).all (d => d * d > n || n % d != 0)

def main(): {IO} () :=
  let primes := (List.range 0 12000).filter isPrime
  IO.print "${primes.length} primes, sum ${primes.sum}"
