-- expect-error: E-TYPE-MISMATCH
-- A lambda takes everything to its right, and `(e: T)` is said of all of `e`: so
-- of the function here, not of the record it gives (SW-7727).
import Std (List, Nat)

type P = { x: Nat, y: Nat }

def ps (xs: List Nat): List P := xs.map (n => { x = n, y = n }: P)
def pairs (xs: List (Nat, Nat)): List P := xs.map ((a, b) => { x = a, y = b }: P)
def meant (xs: List Nat): List P := xs.map (n => ({ x = n, y = n }: P))
