-- A `match` admitted early (after a failed first attempt at the body),
-- called from the next attempt, in a definition with an implicit parameter.
-- The first attempt fails because `choices` can't be used before it is
-- admitted; the inner `match` is admitted then, capturing `a`. A `match`'s
-- helper binds every capture explicitly, so the later call must pass `a`
-- explicitly too: passing it as written, implicitly, made the kernel refuse
-- the outer `match` ("this isn't a function"), and the helper it declared
-- was left without a body, which kept the namespace out of the check cache
-- (SW-6316, Aoc.Common's `Problem.search`).

import Std (List, Nat, Option)

def walk [a: Type] (pending: List a) (weight: a -> Nat) (n: Nat): List a
    decreasing n
:=
  match n with
    | 0 => []
    | Succ k =>
      def choices (x: a): Nat := weight x + k
      match picked: pending.minBy choices with
        | None => []
        | Some chosen => [1, 2].foldLeft [] (found value =>
          match pending.head with
            | None => found
            | Some first => found ++ [first, chosen, ..walk pending weight k])

test "walk" := walk [3, 1] (x => x) 1 == [3, 1, 3, 1]
