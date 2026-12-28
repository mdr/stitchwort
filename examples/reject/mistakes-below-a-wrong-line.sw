-- expect-error: E-UNKNOWN-FIELD
-- A `let` with a wrong value: the mistakes in the lines below it are told too, by one more look at a definition that has failed (SW-8932). So are those below a wrong line run for its effects, and behind and below an `if` line's wrong condition. Before, each was told only once the line above was right.
import Std (Fail, List, Nat, Text)

ability Ask where
  ask: () → {Ask} Nat

def askPlus (n: Nat): {Ask} Nat := Ask.ask () + n

-- The type is written, and the last line uses the name.
def written (n: Nat): Nat :=
  let wide: Nat := n.nope
  let sum := wide + "a"
  match wide with
    | 0 => n + "b"
    | k => k + wide

-- The type is what `take` gives.
def called (xs: List Nat): Nat :=
  let few := xs.take "a"
  if few.length < 3 then few.nope else few.length

-- Nothing says what type `sum` has, so its uses say nothing; what is beside them does.
def unknownType (n: Nat): Nat :=
  let sum := n + "a"
  let twice := sum * 2
  if sum < 3 then n + "b" else twice

def performing (n: Nat): {Ask} Nat :=
  askPlus "a"
  let more := askPlus "b"
  askPlus more + "c"

def ifLines (n: Nat): {Fail} Nat :=
  if n.nope then Fail.fail 3
  if n < 3 then 5
  n + "a"

def wrongType (n: Nat): Nat :=
  let wide: Natt := n
  n + "a"

-- In a proof, only what is wrong whatever the line says.
theorem proved ∀ (n: Nat): 0 ≤ n :=
  let below: n < 3 := nothing
  let same: n = n := missing
  Nat.zeroLe n
