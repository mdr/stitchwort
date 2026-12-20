namespace Probe

import Std (Show)

type Q2 = | MkQ2 (n: Nat) | MkQ3

type Pt = { x: Nat, y: Nat }

instance Pt.instShow: Show Pt := Show.fromText (p => "(${p.x}, ${p.y})")

test "one" := 1 = 1

def main(): {IO} () := IO.print "hi"
