-- A name written twice in one arm's patterns matches only when the parts
-- are equal (docs/proposals/equality-patterns.md): `| Exactly c, Exactly c`
-- is the arm `| Exactly c, Exactly c2 if c = c2`, the same term, so the
-- two versions of `merge` are equal by computing. Proofs see what a guard
-- gives: the arm's equation with the fact `c = c✝`, and below it `c ≠ c✝`.
import Std (Bool, Eq, Void)

type Color = | Red | Green

type Requirement = | AnyColor | Exactly (color: Color) | Clash

def Requirement.merge: Requirement → Requirement → Requirement
  | AnyColor, other => other
  | Exactly c, Exactly c => Exactly c
  | _, _ => Clash

@[allow "guard-repeat"]
def Requirement.mergeByHand: Requirement → Requirement → Requirement
  | AnyColor, other => other
  | Exactly c, Exactly c2 if c = c2 => Exactly c
  | _, _ => Clash

theorem sameTerm: Requirement.merge = Requirement.mergeByHand := byComputing

test "the same colour merges" := (Exactly Red).merge (Exactly Red) == Exactly Red

test "different colours clash" := (Exactly Red).merge (Exactly Green) == Clash

test "any colour takes the other" := Requirement.merge AnyColor (Exactly Green) == Exactly Green

-- `c = c` is stuck on `c`, so this is the arm's equation, given the fact.
theorem mergeSameColor ∀ (c: Color): (Exactly c).merge (Exactly c) = Exactly c := Requirement.merge.eq2 c c byComputing

theorem mergeDifferent ∀ (a b: Color) (h: a ≠ b): (Exactly a).merge (Exactly b) = Clash := match same: a = b with
  | True => (h same.read).impossible
  | False => byComputing

theorem mergeIdempotent ∀ (x: Requirement): x.merge x = x := match x with
  | Exactly c => mergeSameColor c
  | _ => byComputing
