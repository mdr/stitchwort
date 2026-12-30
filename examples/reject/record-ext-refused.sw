-- expect-error: E-UNKNOWN-FIELD
-- Each type that gets no `T.ext` is told why, by name and with a dot.
import Std (Nat)

type Twice = { count: Nat, small: count < 10, both: small = small }

theorem sameTwice ∀ (a b: Twice) (e: a.count = b.count): a = b := Twice.ext a b e

theorem sameTwiceDot ∀ (a b: Twice) (e: a.count = b.count): a = b := a.ext b e

type Shape = | Circle (radius: Nat) | Dot

theorem sameShape ∀ (a b: Shape): a = b := Shape.ext a b

type Made (n: Nat): Prop = | Make (fact: n = n)

theorem sameMade ∀ (a b: Made 0): a = b := Made.ext a b
