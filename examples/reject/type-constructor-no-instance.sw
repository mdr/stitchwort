-- expect-error: E-TYPE-MISMATCH
-- `Two` has no `Functor` instance, so nothing says which of its arguments
-- `f` leaves open (docs/proposals/lawful-monad.md §4.5 item 3).

import Std (Functor)

type Two (a: Type) (b: Type) = | MkTwo (x: a) (y: b)

test "no instance" := Functor.map (MkTwo 1 2) (n => n + 1) == MkTwo 2 2
