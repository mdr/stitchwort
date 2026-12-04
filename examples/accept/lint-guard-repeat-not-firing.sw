-- Guards the lint `guard-repeat` leaves alone: a `==` (a `Bool`, another
-- term), `b = a` with `b` bound first, a comparison that is not the first
-- conjunct, a name used after the fix would remove it, a name bound outside
-- the arm, a named guard, two names that are not both plain variables, and
-- an or-pattern's names.
import Std (Nat, Option, Pair)

def boolEq (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a == b => a
  | _ => 0

def reversed (p: Pair Nat Nat): Nat := match p with
  | (a, b) if b = a => a
  | _ => 0

def second (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a > 0 && a = b => a
  | _ => 0

def used (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b => b
  | _ => 0

def usedInGuard (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b && b > 1 => a
  | _ => 0

def outside (n: Nat) (p: Pair Nat Nat): Nat := match p with
  | (a, b) if n = b => a
  | (a, b) if a = n => b
  | _ => 0

def named (p: Pair Nat Nat): Nat := match p with
  | (a, b) if h: a = b => a
  | _ => 0

def notNames (p: Pair Nat Nat): Nat := match p with
  | (a, b) if a = b + 1 => a
  | (a, b) if a + 1 = b => a
  | _ => 0

type Pt = { x: Nat, y: Nat }

def punned (p: Pt): Nat := match p with
  | { x, y } if x = y => x
  | _ => 0

def oneAlternative (o: Option (Pair Nat Nat)): Nat := match o with
  | Some (a, b) | Some (b, a) if a = b => a
  | _ => 0

def repeatsToo (p: Pair Nat (Pair Nat Nat)): Nat := match p with
  | (a, (a, b)) if a = b => a
  | _ => 0

def header (a b: Nat): Nat := match a with
  | 0 if a = b => 1
  | _ => 0

-- An `if x == y` body the hint leaves alone: one side bound outside the arm,
-- a field, a constant, and the equal branch using the later name.
def bodyOutside (n: Nat) (p: Pair Nat Nat): Nat := match p with | (a, b) => if n == b then a else b + 1

def bodyField (p: Pair Nat Nat): Nat := match p with | (a, b) => if a == p.fst then a else b + 1

def bodyConstant (p: Pair Nat Nat): Nat := match p with | (a, b) => if a == 0 then b else b + 1

def bodyUsesSecond (p: Pair Nat Nat): Nat := match p with | (a, b) => if a == b then b else a + 1
