-- expect-error: E-LET-REFUTABLE
-- The same in a `match reify`, for a part of a tuple.
import Std (Void)

ability Courier where
  quote: (Text, Option Nat) → {Courier} Nat

def Quotes (t: () → {Courier} a): Prop := match reify t with
  | return _ => Void
  | Courier.quote (_, Some weight), _ => weight = 0
