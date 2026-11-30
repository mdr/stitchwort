namespace Probe.Opaque

import Std (Map, Option, Show)

-- (d) today: an opaque definition as the type.
opaque def Token: Type := Nat

opaque def Token.of (n: Nat): Token unfolding Probe.Opaque.Token := n

opaque def Token.number (t: Token): Nat unfolding Probe.Opaque.Token := t

def t1: Token := Token.of 7

def e30: Nat := t1 + 1

def e31: Bool := t1 == Token.of 7

instance Token.instShow: Show Token := Show.fromText (t => "token")

theorem roundTrip ∀ (n: Nat): (Token.of n).number = n := byComputing
