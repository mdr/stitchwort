-- After a `match` or a `rewrite` a handled computation is still the handler's
-- call, so the induction hypothesis and a lemma about `Abort.toOption` can be
-- recognised in the goal (SW-5286).
import Std (Abort, Map, Nat, Option)

def total (m: Map Nat Nat) (keys: List Nat): {Abort} Nat := match keys with
  | [] => 0
  | [k, ..rest] => Abort.need (m.get k) + total m rest

theorem bySplit ∀ (m: Map Nat Nat) (keys: List Nat):
    Abort.toOption (() => total m keys) = Some (Option.getOrElse (Abort.toOption (() => total m keys)) 0) :=
  match keys with
    | [] => byComputing
    | [k, ..rest] =>
      let ih := bySplit m rest
      match found: m.get k with
        | Some x => ?
        | None => ?

theorem byRewrite ∀ (m: Map Nat Nat) (k: Nat) (rest: List Nat)
    (found: m.get k = Some 1)
    (ih: Abort.toOption (() => total m rest) = Some 0):
    Abort.toOption (() => total m [k, ..rest]) = Some 1 :=
  rewrite found then ?
