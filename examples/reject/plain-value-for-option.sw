-- expect-error: E-TYPE-MISMATCH
-- A value where a type that holds one is expected: the note names the
-- constructor that makes it, and says nothing where none fits or two do.
import Std (Date, Nat, Option, Result, Text)

def returned (day: Date): Option Date := day
def three: Option Nat := 3
def sum (n: Nat): Option Nat := Nat.add n 1
def fine (n: Nat): Result Nat Text := n
def either (n: Nat): Result Nat Nat := n
def other (n: Nat): Option Text := n
