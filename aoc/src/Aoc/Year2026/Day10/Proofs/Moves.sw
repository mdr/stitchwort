--| Following part 1's instructions: each robot's own instructions trace a
--| route for it, and a route whose tiles no other robot is on can be
--| followed by instructions to that robot alone.

namespace Aoc.Year2026.Day10.Proofs
import Aoc.Year2026.Day10 (..)
import Aoc.Year2026.Day10.Spec (afterEach, canOccupy, moveOne)
import Aoc.Common (Direction, Position)
import Aoc.Common.Proofs (adjacentStep, stepAdjacent, stepNotSelf)
import Std (Bool, Decidable, DecEq, Eq, Exists, List, Nat, Option)

--| An instruction that can be followed moves its robot one step onto a tile
--| it may occupy that no robot is on.
theorem moveOneElim ∀ (region: Region) (positions: List Position) (index: Nat)
    (direction: Direction) (moved: List Position)
    (followed: moveOne region positions index direction = Some moved):
    ∃ (from next: Position) => positions.get index = Some from
      ∧ from.step direction = Some next
      ∧ canOccupy region next = True
      ∧ next ∉ positions
      ∧ moved = positions.set index next :=
  match here: positions.get index with
    | Some from =>
      match stepped: from.step direction with
        | Some next =>
          match free: (canOccupy region next && next ∉ positions) with
            | True =>
              Witness from
                (Witness next
                  (Both byComputing
                    (Both byComputing
                      (Both free.left
                        (Both
                          (Decidable.notSound (List.decMem next positions) free.right)
                          (Option.someInjective followed).flipped)))))

--| ...and such a step can be followed.
theorem moveOneIntro ∀ (region: Region) (positions: List Position) (index: Nat)
    (direction: Direction) (from next: Position)
    (here: positions.get index = Some from)
    (stepped: from.step direction = Some next)
    (open: canOccupy region next = True)
    (free: next ∉ positions):
    moveOne region positions index direction = Some (positions.set index next) :=
  rewrite here, stepped, open, Decidable.notComplete (List.decMem next positions) free

--| Following some instructions, then more.
theorem afterEachAppend ∀ (region: Region) (positions: List Position) (first more: List (Nat, Direction)):
    afterEach region positions (first ++ more)
      = (afterEach region positions first).flatMap (moved => afterEach region moved more) :=
  match first with
    | [] => byComputing
    | [(index, direction), ..rest] =>
      match followed: moveOne region positions index direction with
        | None => byComputing
        | Some moved => afterEachAppend region moved rest more

--| Following instructions keeps the number of robots.
theorem afterEachLength ∀ (region: Region) (positions: List Position)
    (instructions: List (Nat, Direction)) (final: List Position)
    (ran: afterEach region positions instructions = Some final):
    final.length = positions.length :=
  match instructions with
    | [] => rewrite <- Option.someInjective ran
    | [(index, direction), ..rest] =>
      match followed: moveOne region positions index direction with
        | Some moved =>
          let (Witness from (Witness next (Both here (Both stepped (Both open (Both free same)))))) :=
            moveOneElim region positions index direction moved followed
          rewrite afterEachLength region moved rest final ran, same, List.lengthSet positions index next

--| The instructions to one robot trace a route for it, from where it starts
--| to where it ends, with a step for each of them. Proof idea: by
--| induction on the instructions; one to this robot is a step from where it
--| is, onto a tile it may occupy, and one to another robot leaves it where
--| it is.
theorem trail ∀ (region: Region) (instructions: List (Nat, Direction)) (positions final: List Position)
    (ran: afterEach region positions instructions = Some final)
    (index: Nat) (from to: Position)
    (start: positions.get index = Some from)
    (finish: final.get index = Some to):
    ∃ (steps: List Position) => IsRoute region from steps to
      ∧ steps.length = instructions.count (instruction => instruction.fst == index) :=
  match instructions with
    | [] =>
      let same: positions = final := Option.someInjective ran
      let stays: from = to := Option.someInjective (Eq.trans start.flipped (rewrite same then finish))
      Witness [] (Both (rewrite stays then DecEq.refl to) byComputing)
    | [(robot, direction), ..rest] =>
      match followed: moveOne region positions robot direction with
        | Some moved =>
          let (Witness at (Witness next (Both here (Both stepped (Both open (Both free same)))))) :=
            moveOneElim region positions robot direction moved followed
          rewrite List.countCons rest (robot, direction) (.fst == index) then
            match DecEq.split index robot with
              | Inl equal =>
                let below := List.getSomeLt positions robot at here
                let nowNext: moved.get index = Some next :=
                  rewrite same, equal then List.getSet positions robot next below
                let (Witness steps (Both route length)) :=
                  trail region rest moved final ran index next to nowNext finish
                let wasThere: from = at := Option.someInjective (Eq.trans start.flipped (rewrite equal then here))
                Witness
                  [next, ..steps]
                  (Both
                    (Both (rewrite wasThere then stepAdjacent at direction next stepped) (Both open route))
                    (rewrite <- equal, DecEq.refl index then arithmetic))
              | Inr differ =>
                let kept: moved.get index = Some from :=
                  rewrite same, List.getSetOther positions robot next index differ then start
                let (Witness steps (Both route length)) := trail region rest moved final ran index from to kept finish
                Witness steps
                  (Both route
                    (rewrite DecEq.falseOfNe [x := robot] [y := index] (same => differ same.flipped) then arithmetic))

--| A robot can follow a route whose tiles no other robot is on, by
--| instructions to it alone, one for each step. Proof idea: by induction on
--| the route; each step is in some direction (`adjacentStep`), and the tile
--| it moves onto is free, as no other robot is on the route and the robot
--| itself is a step away.
theorem followRoute ∀ (region: Region) (index: Nat) (steps: List Position)
    (from to: Position) (positions: List Position)
    (here: positions.get index = Some from)
    (route: IsRoute region from steps to)
    (clear: ∀ (tile ∈ steps) (other: Nat) => positions.get other = Some tile → other = index):
    ∃ (instructions: List (Nat, Direction)) => afterEach region positions instructions = Some (positions.set index to)
      ∧ instructions.length = steps.length :=
  match steps with
    | [] =>
      let stays: from = to := DecEq.sound route
      Witness [] (Both (rewrite <- stays, List.setSame positions index from here) byComputing)
    | [next, ..rest] =>
      let (Witness direction stepped) := adjacentStep from next route.left
      let below := List.getSomeLt positions index from here
      let free: next ∉ positions := member =>
        let (Witness other got) := List.getOfMem positions next member
        let isIndex := clear next (Inl byComputing) other got
        let stays: from = next := Option.someInjective (Eq.trans here.flipped (rewrite <- isIndex then got))
        stepNotSelf from direction (rewrite <- stays at stepped then stepped)
      let moved := positions.set index next
      let nowNext: moved.get index = Some next := List.getSet positions index next below
      let clearMoved: ∀ (tile ∈ rest) (other: Nat) => moved.get other = Some tile → other = index :=
        tile member other got =>
          match DecEq.split other index with
            | Inl same => same
            | Inr differ =>
              clear tile (Inr member) other (rewrite List.getSetOther positions index next other differ at got then got)
      let (Witness instructions (Both ran length)) :=
        followRoute region index rest next to moved nowNext route.right.right clearMoved
      Witness
        [(index, direction), ..instructions]
        (Both
          (rewrite moveOneIntro region positions index direction from next here stepped route.right.left free,
              <- List.setSet positions index next to then
            ran)
          (arithmetic))
