-- expect-error: E-TYPE-MISMATCH
-- `-` on a type with `Add` but no `Sub` instance: `-` is `Sub.sub`, and
-- the note says which instance is missing.
import Std (Int)

type Point = { x: Int, y: Int }

def Point.add (p q: Point): Point := { x = p.x + q.x, y = p.y + q.y }

instance Point.instAdd: Add Point :=
  { zero = { x = 0, y = 0 }, add = Point.add, zeroAdd = Point.zeroAdd, assoc = Point.assoc, comm = Point.comm }

theorem Point.zeroAdd ∀ (p: Point): Point.add { x = 0, y = 0 } p = p := match p with
  | { x, y } => rewrite Int.zeroAdd x, Int.zeroAdd y

theorem Point.assoc ∀ (p q r: Point): Point.add (Point.add p q) r = Point.add p (Point.add q r) :=
  rewrite Int.addAssoc p.x q.x r.x, Int.addAssoc p.y q.y r.y

theorem Point.comm ∀ (p q: Point): Point.add p q = Point.add q p := rewrite Int.addComm p.x q.x, Int.addComm p.y q.y

def diff (p q: Point): Point := p + q - p
