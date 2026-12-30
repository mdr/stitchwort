-- expect-error: E-TYPE-MISMATCH
-- `List.map.failTime` here takes the empty row, since nothing in the type of
-- `f` says its abilities as a row: said at the statement once the proof doesn't
-- fit it (SW-5628).
import Std (Effect, List, Nat)

theorem mapTime ∀ [op: Type] [res: op → Type] (xs: List Nat)
    (f: Nat → Effect.Comp op res Nat) (fTime: Nat → Nat):
    List.map.failTime xs f fTime ≤ xs.sumBy fTime + xs.length + 1 :=
  List.mapFailTimeLe xs f fTime
