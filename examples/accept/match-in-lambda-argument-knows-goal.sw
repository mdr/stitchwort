-- A `match` in a lambda passed to a lemma whose other arguments are `_`s
-- and variables (SW-5220, from AoC 2018 day 3's sweep proof). The lemma's
-- conclusion mentions `rects`, written as a variable, so it is compared with
-- the goal first, as one mentioning only `_`s is: `p1` and `p2` are known
-- before the lambda is checked, and the `match` finds `rect.corner.x ≤ x`
-- inside both sides once they compute. Checked before the comparison, the
-- lambda's type was `?p1 rect = ?p2 rect`, the `match` found nothing to
-- generalise, and its first arm solved `p2` as `p1`: the call then proved
-- `count rects p1 = count rects p1`.

import Std (Bool, List, Nat)

type Point = { x: Nat, y: Nat }

type Rect = { corner: Point, right: Nat, bottom: Nat }

def Rect.contains (rect: Rect) (point: Point): Bool :=
  rect.corner.x ≤ point.x && point.x < rect.right && rect.corner.y ≤ point.y && point.y < rect.bottom

def Rect.spans (rect: Rect) (x: Nat): Bool := rect.corner.x ≤ x && x < rect.right

def coveredBy (rects: List Rect) (point: Point): Nat := rects.count (.contains point)

theorem coveredBySpans ∀ (rects: List Rect) (x y: Nat):
    coveredBy rects { x, y } = rects.count (rect => rect.spans x && (rect.corner.y ≤ y && y < rect.bottom)) :=
  List.countCongMem rects _ _ (rect _ =>
    match rect.corner.x ≤ x, x < rect.right with
      | True, True => byComputing
      | True, False => byComputing
      | False, _ => byComputing)

-- The same step in a `calc`, as the day wrote it.
theorem coveredBySpansCalc ∀ (rects: List Rect) (x y: Nat):
    coveredBy rects { x, y } = rects.count (rect => rect.spans x && (rect.corner.y ≤ y && y < rect.bottom)) :=
  calc coveredBy rects { x, y }
    _ = rects.count (rect => rect.spans x && (rect.corner.y ≤ y && y < rect.bottom)) :=
      List.countCongMem rects _ _ (rect _ =>
        match rect.corner.x ≤ x, x < rect.right with
          | True, True => byComputing
          | True, False => byComputing
          | False, _ => byComputing)
