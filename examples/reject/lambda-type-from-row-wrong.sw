-- expect-error: E-TYPE-MISMATCH
import Std (List, Nat, Option, Parse, Text)

type Token = | Num (n: Nat) | Plus

type Placed = { value: Token, offset: Nat }

-- The pattern is for a token without its place, but the row reads `Placed`.
def number (): {Parse Placed} Nat := Parse.one "a number" (match some | Num n => n)
