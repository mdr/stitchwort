-- expect-error: E-TYPE-MISMATCH
-- A section called in place performs what the method it names does, which the
-- function has to allow (SW-9143).
import Std (Fail, Nat)

type Box = { note: Nat }

def Box.checked (box: Box) (by: Nat): {Fail} Nat := if box.note == 0 then Fail.fail "empty" else box.note + by

def quiet (box: Box): Nat := (.checked) box 4
