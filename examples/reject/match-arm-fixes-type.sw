-- expect-error: E-TYPE-MISMATCH
-- No type is expected of these `match`es, so the first arm checked says
-- what it is, and arms are checked in the order of the cases, which needn't
-- be the order written: in `name` the third arm written, a `Text`, is
-- checked first, and the three arms that are numbers are the ones refused.
-- Each error marks the arm that settled the type and says so (SW-8075).
import Std (Nat, Text, Option)

type Shape = | Circle (r: Nat) | Square (s: Nat) | Dot

def name (shape: Shape) (other: Option Nat): Text :=
  let said := match shape, other with
    | Circle r, Some n => r + n
    | Square s, _ => s
    | _, None => "nothing"
    | Dot, Some n => n
  "x"

def simple (shape: Shape): Text :=
  let said := match shape with
    | Circle r => r
    | Square s => "square"
    | Dot => 0
  "x"
