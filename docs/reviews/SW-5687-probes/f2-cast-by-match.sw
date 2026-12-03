namespace Prog

-- An equality of the user's own: matching on its proof is a cast with no `J`.
type Same (a: Type): Type → Prop = | Here: Same a a

def carry [a b: Type] (h: Same a b) (x: a): b := match h with | Here => x

theorem natIsBool: Same Nat Bool := ?

def direct(): {IO} () := if carry natIsBool 7 then IO.print "a" else IO.print "b"

def shown(): {IO} () := IO.print "${carry natIsBool 7}"

test "carried" := carry natIsBool 7
