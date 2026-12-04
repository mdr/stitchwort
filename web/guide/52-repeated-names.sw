-- Write a name twice in one case's patterns and the case matches only when
-- those parts are equal: `| Exactly c, Exactly c` is two of the same colour.
-- It is a condition written for you, `| Exactly c, Exactly d if c = d`, so
-- proofs see the fact `c = c✝` in the case and its negation below it.
type Colour = | Red | Green | Blue

type Paint = | Any | Exactly (colour: Colour) | Clash

def Paint.merge: Paint → Paint → Paint
  | Any, other => other
  | other, Any => other
  | Exactly c, Exactly c => Exactly c
  | _, _ => Clash

test "same colour" := (Exactly Red).merge (Exactly Red) == Exactly Red
test "two colours" := (Exactly Red).merge (Exactly Blue) == Clash

-- How many neighbours are equal: `[a, a, ..rest]` starts with a pair.
def pairs: List Nat → Nat
  | [a, a, ..rest] => 1 + pairs rest
  | [_, ..rest] => pairs rest
  | [] => 0

test "equal pairs" := pairs [1, 1, 2, 3, 3] == 2
