-- expect-error: E-UNKNOWN-NAME
-- `Eq`, another language's name for the interface that is `DecEq` here, is
-- told so wherever it is written; and an interface written as an ability,
-- how a function asks for it.
type Colour = | Red | Blue

def asParameter [auto eq: Eq a] (x y: a): Bool := x == y

instance Colour.instEq: Eq Colour := { decide = _ => _ => True }

def asAbility (x y: a): {Eq a} Bool := x == y

def interfaceAsAbility (x y: a): {DecEq a} Bool := x == y

def right [auto decEq: DecEq a] (x y: a): Bool := x == y
