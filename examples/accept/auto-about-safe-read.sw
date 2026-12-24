-- An `[auto]` argument about an element read safely before it: whether it can
-- be found is asked with the read's own bound proved first, as at the end of
-- the declaration, so a `cases then` or an unnamed `match` holding one isn't
-- given up on.
import Std (Bool, List, Nat)

def needP (e: Nat) [auto ok: Nat.pow 2 (Succ e) ≠ 0 ∨ e = 7]: Nat := e

def big (xs: List Nat) (n: Nat) [auto ok: 3 ≤ xs.length + n]: Nat := n

theorem viaCases ∀ (g: Nat -> Bool)
    (hg: ∀ (k n: Nat) => g n = True)
    (xs: List Nat) (a n: Nat)
    (ha: a < xs.length):
    g n = True :=
  cases then hg (needP (xs.getLt a)) n

-- `big` wants the `match`'s equation, and `needP` is judged with it.
theorem viaMatch ∀ (g: Nat -> Bool)
    (hg: ∀ (k n: Nat) => g n = True)
    (xs ys: List Nat) (a n: Nat)
    (ha: a < ys.length):
    g n = True :=
  hg
    (match xs.length with
      | 0 => 0
      | Succ _ => big xs 2 + needP (ys.getLt a + xs.length))
    n

-- In a local definition the bounds aren't lifted to theorems of their own.
def matchInLocal (xs ys: List Nat) (a: Nat) (ha: a < ys.length): Nat :=
  def inner (k: Nat): Nat := match xs.length with
    | 0 => 0
    | Succ _ => big xs 2 + needP (ys.getLt a + xs.length)
  inner 3

def ifInLocal (xs ys: List Nat) (a: Nat) (ha: a < ys.length): Nat :=
  def inner (k: Nat): Nat := if k >= xs.length || a == 4 then 0 else xs.getLt k + needP (ys.getLt a)
  inner 3

-- In a definition's own body they are, and the goal is decided as written
-- there too.
def inBody (xs: List Nat) (a: Nat) (ha: a < xs.length): Nat := needP (xs.getLt a)

-- An `[auto]` argument that is data isn't settled early: the last line of
-- each fixes `tag`'s, where a search would pick some other number.
type Tag (k: Nat) = | MkTag

def tag [auto k: Nat]: Tag k := MkTag

def same [k: Nat] (t u: Tag k): Nat := k

def need (n: Nat) [auto ok: n <= 5]: Nat := n

def dataBefore (b x: Nat) (hb: b <= 5) (three: Tag 3): Nat :=
  let t := tag
  let r := if x == 3 || x == 4 then 0 else need b
  r + same t three

def dataInBranch (xs: List Nat) (a b x: Nat) (three: Tag 3): Nat :=
  if a >= xs.length || b > 5 then 0
  else if xs.getLt a == x then 0
  else if x == 3 || x == 4 then 0
  else
    let t := tag
    need b + same t three
