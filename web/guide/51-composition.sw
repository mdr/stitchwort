-- `g ∘ f` runs `f`, then `g`; `g << f` is the same, and `f >> g` writes it
-- in the order the steps run. A composite is a function like any other.
import Std (Function, id)

type Player = { name: Text, score: Nat }

def players: List Player := [{ name = "Ann", score = 30 }, { name = "Bo", score = 4 }]

def label: Player → Text := .score >> (n => "${n} points")

def double (n: Nat): Nat := n * 2

def succ (n: Nat): Nat := n + 1

test "labels" := players.map label == ["30 points", "4 points"]
test "both ways round" := (double ∘ succ) 3 == 8 ∧ (succ >> double) 3 == 8

-- Laws about composites are proved pointwise: `Function.ext` turns a proof
-- for every argument into an equation of functions.
theorem forwardIsBackward: succ >> double = double ∘ succ := byComputing

theorem plusTwoThenThree: (n => n + 3) ∘ (n => n + 2) = (n => n + 5) := Function.ext (n => byComputing)

-- An inverse is `g ∘ f = id`, from `g (f x) = x`.
def pred (n: Nat): Nat := n - 1

theorem predSucc ∀ (n: Nat): pred (succ n) = n := arithmetic

theorem predAfterSucc: pred ∘ succ = (id: Nat → Nat) := Function.leftInverse predSucc
