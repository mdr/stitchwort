-- expect-error: E-TYPE-MISMATCH
-- Prefix `-` on a type with `Add` and `Sub` but no `Neg` instance: `-x` is
-- `Neg.neg`, and the note says which instance is missing.
import Std (Int)

type Point = { x: Int, y: Int }

def Point.add (p q: Point): Point := { x = p.x + q.x, y = p.y + q.y }

def Point.minus (p q: Point): Point := { x = p.x - q.x, y = p.y - q.y }

instance Point.instAdd: Add Point :=
  { zero = { x = 0, y = 0 }, add = Point.add, zeroAdd = Point.zeroAdd, assoc = Point.assoc, comm = Point.comm }

instance Point.instSub: Sub Point := { add = Point.instAdd, sub = Point.minus, addSub = Point.addSub }

theorem Point.zeroAdd ∀ (p: Point): Point.add { x = 0, y = 0 } p = p := match p with
  | { x, y } => rewrite Int.zeroAdd x, Int.zeroAdd y

theorem Point.assoc ∀ (p q r: Point): Point.add (Point.add p q) r = Point.add p (Point.add q r) :=
  rewrite Int.addAssoc p.x q.x r.x, Int.addAssoc p.y q.y r.y

theorem Point.comm ∀ (p q: Point): Point.add p q = Point.add q p := rewrite Int.addComm p.x q.x, Int.addComm p.y q.y

theorem Point.addSub ∀ (p q: Point): Point.minus (Point.add p q) q = p := match p with
  | { x, y } => rewrite Int.addSub x q.x, Int.addSub y q.y

def back (p q: Point): Point := p - -q
