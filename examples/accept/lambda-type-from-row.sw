-- metrics: retry last_check: rescued
-- What `Parse.one` reads is said only by the row of the function around it, and
-- the lambda's record pattern needs it. (SW-3309)
import Std (List, Nat, Option, Parse, Result, Text)

type Token = | Num (n: Nat) | Plus

type Placed = { value: Token, offset: Nat }

def number (): {Parse Placed} Nat := Parse.one "a number" (match some | { value = Num n, .. } => n)

def sum (): {Parse Placed} Nat :=
  let first := Parse.one "a number" (match some | { value = Num n, .. } => n)
  Parse.one "a plus" (match some | { value = Plus, .. } => ())
  first + number()

test "a sum is read" :=
  let tokens := [{ value = Num 2, offset = 0 }, { value = Plus, offset = 1 }, { value = Num 3, offset = 2 }]
  match Parse.run tokens sum with
    | Ok total => total == 5
    | Err failure => False
