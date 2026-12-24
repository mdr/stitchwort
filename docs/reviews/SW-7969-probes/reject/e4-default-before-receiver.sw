-- expect-error: E-DOT-NO-RECEIVER
-- A default before the receiver's parameter: refused before and after, with the same message.
import Std (Fail, IO, List, Nat)

type Box = { n: Nat }

type Wrap = { box: Box, extra: Nat }

-- A default before the receiver's parameter.
def Box.odd (by: Nat := 1) (box: Box) (body: () → {Fail} Nat): {Fail} Nat := box.n + by + body ()

def seven(): {Fail} Nat := 7

def oddOrder (box: Box): {Fail} Nat := box.odd seven

def oddGiven (box: Box): {Fail} Nat := box.odd seven (by := 4)
