-- expect-error: E-UNKNOWN-FIELD
-- Only `bad`, `Bad`, `Shut.open` and `ping` are reported. The rest is right, though the first way of checking a theorem here fails with an error about a failed definition: another way gets it right.
import Std (Char, Eq, Nat, Option)

def bad (n: Nat): Nat := n.nope

def Bad (n: Nat): Type := if n.nope then Nat else Char

type Pair = { left: Nat, right: Nat }

ability Src (t: Type) where
  next: () → {Src t} t

def natSrc(): {Src Nat} Nat := Src.next()

def pairSrc(): {Src Pair} Pair := Src.next()

--| Doesn't depend on `u`, so any type will do for it.
def Ph (u: Type) (n: Nat): Prop := n = n

theorem ph ∀ (p: () → {Src t} a) (n: Nat): Ph t n := byComputing

theorem phOf ∀ (f: t → Nat) (p: () → {Src t} a) (n: Nat): Ph t n := byComputing

--| First with `t` as `Char`, from the goal, which `natSrc` doesn't fit.
theorem anotherWay: Ph Char (bad 0) := ph natSrc (bad 0)

--| First with `pair` as a `Bad 0`, which has no fields to take apart.
theorem takenApart: Ph (Bad 0) 0 := phOf (pair => (let { left, right } := pair; left + right)) pairSrc 0

type Shut = { inside: Nat }

type Case = { inside: Nat }

def Shut.open (shut: Shut): Bad 0 := shut.inside.nope

def Case.open (case: Case): Pair := { left = case.inside, right = 0 }

def caseSrc(): {Src Case} Case := Src.next()

--| First with `box` as a `Shut`, so that `box.open` is `Shut.open box`, a `Bad 0`.
theorem opened: Ph Shut 0 := phOf (box => (let { left, right } := box.open; left + right)) caseSrc 0

--| What it is of only `o` says.
def Held (o: Option Nat): Type := match o with
  | None => Bad 0
  | Some _ => Pair

--| The `match` on `o` makes `held` a `Pair`.
def refined (o: Option Nat) (held: Held o): Nat := match o with
  | None => 0
  | Some _ =>
    let { left, right } := held
    left + right

--| `ping` and `pong` call each other, and so do `Ping` and `Pong`, which are right.
def ping (n: Nat): Nat := match n with
  | 0 => n.nope
  | Succ m => pong m

def pong (n: Nat): Nat := match n with
  | 0 => 0
  | Succ m => ping m

def Ping (n: Nat): Type := match n with
  | 0 => Pair
  | Succ m => Pong m

def Pong (n: Nat): Type := match n with
  | 0 => Pair
  | Succ m => Ping m

def pinged (ball: Ping 2): Nat :=
  let { left, right } := ball
  left + right

type Other = { name: Nat }

type House = { stock: Nat }

def houseSrc(): {Src House} House := Src.next()

--| First with `x` as an `Other`, which has no `stock`.
theorem field: Ph Other 0 := phOf (x => x.stock + x.stock) houseSrc 0
