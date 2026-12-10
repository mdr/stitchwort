-- expect-error: E-TYPE-MISMATCH
-- `Two`'s instances of the two interfaces `both` asks for leave different
-- arguments open, so `f` could be `a => Two a b` or `b => Two a b`: it isn't
-- guessed (docs/proposals/lawful-monad.md §4.5 item 3).

import Std (Option)

type Two (a: Type) (b: Type) = | MkTwo (x: a) (y: b)

interface Firsts (f: Type → Type) = { firsts: [a: Type] → f a → Option a }

interface Seconds (f: Type → Type) = { seconds: [a: Type] → f a → Option a }

instance twoFirsts: Firsts (a => Two a b) := { firsts = match | MkTwo x _ => Some x }

instance twoSeconds: Seconds (b => Two a b) := { seconds = match | MkTwo _ y => Some y }

def both [f: Type → Type] [auto l: Firsts f] [auto r: Seconds f] [a: Type] (x: f a): Option a := Firsts.firsts x

test "ambiguous" := both (MkTwo 1 2) == Some 1
