namespace Prog

theorem natIsBool: Nat = Bool := ?

type Box = | MkBox (h: Nat = Bool)

-- The proof leaves the box inside a definition, not at the cast.
def proofOf (b: Box): Nat = Bool := match b with | MkBox h => h

def via (b: Box) (n: Nat): Bool := J (t p => t) n (proofOf b)

theorem proofOfT ∀ (b: Box): Nat = Bool := match b with | MkBox h => h

def viaT (b: Box) (n: Nat): Bool := J (t p => t) n (proofOfT b)

def viaDef(): {IO} () := if via (MkBox natIsBool) 7 then IO.print "a" else IO.print "b"

def viaTheorem(): {IO} () := if viaT (MkBox natIsBool) 7 then IO.print "a" else IO.print "b"

def shown(): {IO} () := IO.print "${via (MkBox natIsBool) 7}"
