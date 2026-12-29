-- expect-error: E-TYPE-MISMATCH
-- Two arguments beside each other that fit in the other order are said to.
-- Only where the call has no error with the two exchanged: not for one that
-- is simply wrong, nor beside a `?`, which fits anywhere.
import Std (List, Text)

def scale (factor: Nat) (name: Text): Text := "${factor} ${name}"

def total (xs: List Nat): Nat := xs.foldLeft (acc x => acc + x) 0

def first: Text := scale "metres" 3

def second (n: Nat): Text := scale (Text.append "a" "b") (n + 1)

def wrong: Text := scale "metres" "feet"

def beside: Text := scale "metres" ?
