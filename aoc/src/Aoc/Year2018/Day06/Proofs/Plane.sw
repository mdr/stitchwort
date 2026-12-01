--| Facts about the plane the proofs need, none of them about day 6: a
--| place between two others on both axes is on a shortest path between
--| them (`distanceThrough`), and clamping a place into a box gives such a
--| place for every place in the box (`clampThrough`), on the box's edge
--| when the place was outside it (`clampOnEdge`). They are candidates for
--| `Aoc.Common`.

namespace Aoc.Year2018.Day06.Proofs
import Aoc.Common (..)
import Aoc.Common.Proofs (boxContains, boxMemEdge, boxMemLocations, boxOnEdge)
import Std (Bool, Int, List, Nat)

-- Common candidates

--| The Manhattan distance, spelled out.
theorem distanceAbs ∀ (p q: Coords f): p.distance q = (p.x - q.x).natAbs + (p.y - q.y).natAbs := byComputing

--| `q` lies between `p` and `c`, on a line.
def IntBetween (p q c: Int): Prop := (p ≤ q ∧ q ≤ c) ∨ (c ≤ q ∧ q ≤ p)

--| On a line, going by way of a point between costs nothing extra.
theorem intThrough ∀ (p q c: Int) (between: IntBetween p q c): (p - c).natAbs = (p - q).natAbs + (q - c).natAbs :=
  match between with
    | Inl (lower, upper) => arithmetic
    | Inr (lower, upper) => arithmetic

--| `q` lies between `p` and `c` on both axes: on a shortest path from `p` to `c`.
def Between (p q c: Coords f): Prop := IntBetween p.x q.x c.x ∧ IntBetween p.y q.y c.y

--| By way of a place between costs nothing extra.
theorem distanceThrough ∀ (p q c: Coords f) (between: Between p q c): p.distance c = p.distance q + q.distance c :=
  let alongX := intThrough p.x q.x c.x between.left
  let alongY := intThrough p.y q.y c.y between.right
  rewrite distanceAbs p c, distanceAbs p q, distanceAbs q c then arithmetic

--| `v` clamped into `low ..= high`.
def clampInt (v low high: Int): Int :=
  if v < low then low
  else if high < v then high
  else v

--| The nearest place in the box: each coordinate clamped into the box's range.
def Box.clamp (box: Box f) (coords: Coords f): Coords f :=
  { x = clampInt coords.x box.low.x box.high.x, y = clampInt coords.y box.low.y box.high.y }

--| A clamped value lies between the value and anything in the range.
theorem clampIntBetween ∀ (v low high c: Int)
    (above: low ≤ c)
    (below: c ≤ high):
    IntBetween v (clampInt v low high) c :=
  match l: v < low with
    | True => Inl (arithmetic, arithmetic)
    | False =>
      match h: high < v with
        | True => Inr (arithmetic, arithmetic)
        | False =>
          match o: v <= c with
            | True => Inl (arithmetic, arithmetic)
            | False => Inr (arithmetic, arithmetic)

--| The clamped place lies between the place and every place in the box.
theorem clampThrough ∀ (box: Box f) (coords c: Coords f) (inside: box.contains c):
    Between coords (box.clamp coords) c :=
  let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
  (
    clampIntBetween coords.x box.low.x box.high.x c.x lowX highX,
    clampIntBetween coords.y box.low.y box.high.y c.y lowY highY
  )

--| A clamped value is in the range, when the range isn't empty.
theorem clampIntIn ∀ (v low high: Int) (nonempty: low ≤ high): low ≤ clampInt v low high ∧ clampInt v low high ≤ high :=
  match l: v < low with
    | True => (arithmetic, arithmetic)
    | False =>
      match h: high < v with
        | True => (arithmetic, arithmetic)
        | False => (arithmetic, arithmetic)

--| The clamped place is in the box, when the box isn't empty.
theorem clampContains ∀ (box: Box f) (coords: Coords f)
    (nonempty: box.low.x ≤ box.high.x ∧ box.low.y ≤ box.high.y):
    box.contains (box.clamp coords) :=
  let (lowX, highX) := clampIntIn coords.x box.low.x box.high.x nonempty.left
  let (lowY, highY) := clampIntIn coords.y box.low.y box.high.y nonempty.right
  (boxContains box (box.clamp coords)).backward (lowX, highX, lowY, highY)

--| Clamping a value outside the range lands on an end of it, at least a step away.
theorem clampIntOut ∀ (v low high: Int)
    (nonempty: low ≤ high)
    (outside: (low <= v && v <= high) = False):
    (clampInt v low high = low ∨ clampInt v low high = high) ∧ 1 ≤ (v - clampInt v low high).natAbs :=
  match l: v < low with
    | True => (Inl byComputing, arithmetic)
    | False =>
      match h: high < v with
        | True => (Inr byComputing, arithmetic)
        | False => (arithmetic: Void).impossible

--| Clamping a place outside a non-empty box lands on the box's edge, at
--| least a step away: the place is outside the range on one axis, where
--| clamping lands on an end (`clampIntOut`).
theorem clampOnEdge ∀ (box: Box f) (coords: Coords f)
    (nonempty: box.low.x ≤ box.high.x ∧ box.low.y ≤ box.high.y)
    (outside: box.contains coords = False):
    box.onEdge (box.clamp coords) ∧ 1 ≤ coords.distance (box.clamp coords) :=
  let inBox := clampContains box coords nonempty
  let apart := distanceAbs coords (box.clamp coords)
  match xIn: (box.low.x <= coords.x && coords.x <= box.high.x) with
    | False =>
      let (atEnd, step) := clampIntOut coords.x box.low.x box.high.x nonempty.left xIn
      match atEnd with
        | Inl atLow => ((boxOnEdge box _).backward (inBox, Inl atLow), arithmetic)
        | Inr atHigh => ((boxOnEdge box _).backward (inBox, Inr (Inl atHigh)), arithmetic)
    | True =>
      match yIn: (box.low.y <= coords.y && coords.y <= box.high.y) with
        | False =>
          let (atEnd, step) := clampIntOut coords.y box.low.y box.high.y nonempty.right yIn
          match atEnd with
            | Inl atLow => ((boxOnEdge box _).backward (inBox, Inr (Inr (Inl atLow))), arithmetic)
            | Inr atHigh => ((boxOnEdge box _).backward (inBox, Inr (Inr (Inr atHigh))), arithmetic)

--| A step along the `x` axis is as long as its size.
theorem distanceShiftX ∀ (p: Coords f) (k: Int): p.distance { x = p.x + k, y = p.y } = k.natAbs :=
  rewrite distanceAbs p _ then arithmetic

--| A step along the `y` axis is as long as its size.
theorem distanceShiftY ∀ (p: Coords f) (k: Int): p.distance { x = p.x, y = p.y + k } = k.natAbs :=
  rewrite distanceAbs p _ then arithmetic

--| A value lies between itself and anything.
theorem intBetweenSame ∀ (v c: Int): IntBetween v v c :=
  if below: v ≤ c then Inl (arithmetic, below) else Inr (arithmetic, arithmetic)

--| From a place on a box's edge, there are places straight out from the box
--| as far away as you like, with the edge place between them and every place
--| in the box: step out across whichever side the place is on.
theorem outward ∀ (box: Box f) (edge: Coords f) (onEdge: box.onEdge edge) (steps: Nat):
    ∃ (far: Coords f) => (∀ (c: Coords f) => box.contains c → Between far edge c) ∧ edge.distance far = steps :=
  let (_, side) := (boxOnEdge box edge).forward onEdge
  match side with
    | Inl atLow => (
      { x = edge.x + (0 - steps.toInt), y = edge.y },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (Inl (arithmetic, arithmetic), intBetweenSame edge.y c.y),
      rewrite distanceShiftX edge (0 - steps.toInt), Int.natAbsNegate steps.toInt, Int.natAbsToInt steps
    )
    | Inr (Inl atHigh) => (
      { x = edge.x + steps.toInt, y = edge.y },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (Inr (arithmetic, arithmetic), intBetweenSame edge.y c.y),
      rewrite distanceShiftX edge steps.toInt, Int.natAbsToInt steps
    )
    | Inr (Inr (Inl atLow)) => (
      { x = edge.x, y = edge.y + (0 - steps.toInt) },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (intBetweenSame edge.x c.x, Inl (arithmetic, arithmetic)),
      rewrite distanceShiftY edge (0 - steps.toInt), Int.natAbsNegate steps.toInt, Int.natAbsToInt steps
    )
    | Inr (Inr (Inr atHigh)) => (
      { x = edge.x, y = edge.y + steps.toInt },
      c inside =>
        let (lowX, highX, lowY, highY) := (boxContains box c).forward inside
        (intBetweenSame edge.x c.x, Inr (arithmetic, arithmetic)),
      rewrite distanceShiftY edge steps.toInt, Int.natAbsToInt steps
    )
