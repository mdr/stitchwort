--| Part 2's move: the search for the cells a push must empty never reaches
--| its limit (`pushCellsFound`), and the boxes it pushes move only into free
--| cells (`pushedOk`), so a blocked move moves nothing
--| (`blockedMovesNothing`), with nothing overlapping before a move nothing
--| overlaps after it (`moveWideSeparate`), which makes every box whole
--| (`wholeOfSeparate`), and no box moves onto one that stays, so the number
--| of boxes is kept (`moveWideCount`).

namespace Aoc.Year2024.Day15.Proofs
import Aoc.Common (Direction, Offset)
import Aoc.Common.Proofs (offsetStepComm, offsetStepInjective, offsetStepOpposite)
import Aoc.Year2024.Day15 (..)
import Aoc.Year2024.Day15.Spec (..)
import Std (And, Bool, Decidable, Eq, Exists, Iff, InfiniteGraph, List, Nat, Option, Or, Set, Void)

--| A cell a box covers after a step is one it moves into, or one of its own.
theorem frontOrOwn ∀ (box: Cell) (direction: Direction) (cell: Cell)
    (covered: cell ∈ cellsOf (box.step direction)):
    (cell ∈ frontOf box direction) ∨ (cell ∈ cellsOf box) :=
  if atBox: cell = box then Inr (Inl atBox.flipped)
  else if atRight: cell = box.step Right then Inr (Inr (Inl atRight.flipped))
  else
    let notOwn: ¬(cell ∈ cellsOf box) := match
      | Inl same => atBox same.flipped
      | Inr (Inl same) => atRight same.flipped
      | Inr (Inr none) => none
    Inl
      (List.memFilterIntro
        (cellsOf (box.step direction))
        (other => other ∉ cellsOf box)
        covered
        (rewrite Decidable.toBoolOfNot (List.decMem cell (cellsOf box)) notOwn))

--| A cell some boxes move into is free for them: not a wall, and every box
--| covering it is in `group`, so moves too.
def Clear (warehouse: Warehouse) (group: Set Cell) (cell: Cell): Prop :=
  (warehouse.walls.contains cell = False) ∧ (∀ (box ∈ warehouse.boxes) => Covers box cell → box ∈ group)

--| `group` is a set of boxes, and every cell one of them moves into is free.
def GroupOk (warehouse: Warehouse) (direction: Direction) (group: Set Cell): Prop :=
  ∀ (box ∈ group) => (box ∈ warehouse.boxes) ∧ (∀ (cell ∈ frontOf box direction) => Clear warehouse group cell)

--| `boxesAt` finds every box covering a cell, and nothing else.
theorem coversInBoxesAt ∀ (warehouse: Warehouse) (box cell: Cell)
    (boxed: box ∈ warehouse.boxes)
    (covers: Covers box cell):
    box ∈ warehouse.boxesAt cell :=
  let near: box ∈ [cell, cell.step Left] := match covers with
    | Inl atBox => Inl atBox.flipped
    | Inr (Inl atRight) => Inr (Inl (rewrite <- atRight then offsetStepOpposite box Right))
    | Inr (Inr none) => none.impossible
  List.memFilterIntro [cell, cell.step Left] (other => other ∈ warehouse.boxes) near boxed

theorem inBoxesAtCovers ∀ (warehouse: Warehouse) (box cell: Cell)
    (found: box ∈ warehouse.boxesAt cell):
    (box ∈ warehouse.boxes) ∧ (Covers box cell) :=
  match List.memFilter [cell, cell.step Left] (other => other ∈ warehouse.boxes) found with
    | Both near boxed =>
      Both boxed
        (match near with
          | Inl atCell => Inl atCell.flipped
          | Inr (Inl atLeft) => Inr (Inl (rewrite <- atLeft then offsetStepOpposite cell Left))
          | Inr (Inr none) => none.impossible)

--| The cells the search from the robot's next cell finds are never more
--| than its limit: each is that cell, or one a box moves into, and a box
--| moves into at most two cells.
theorem pushCellsFound ∀ (warehouse: Warehouse) (direction: Direction):
    ∃ (cells: Set Cell) => (warehouse.pushGraph direction).reachableAtMost
      [warehouse.robot.step direction]
      (2 * warehouse.boxes.size + 1)
      = Some cells :=
  let next := warehouse.robot.step direction
  let fronts := warehouse.boxes.toList.flatMap (box => frontOf box direction)
  let few: ∀ (box: Cell) => (frontOf box direction).length ≤ 2 := box =>
    List.lengthFilterLe (cellsOf (box.step direction)) (cell => cell ∉ cellsOf box)
  InfiniteGraph.reachableAtMostOfBound
    (warehouse.pushGraph direction)
    [next]
    (2 * warehouse.boxes.size + 1)
    [next, ..fronts]
    (arithmetic [
      List.lengthFlatMapLe warehouse.boxes.toList (box => frontOf box direction) 2 (box member => few box),
      Set.sizeToList warehouse.boxes
    ])
    (cell (source, path, member, walked) =>
      let atSource: source ∈ [next, ..fronts] := match member with
        | Inl same => Inl same
        | Inr none => none.impossible
      InfiniteGraph.walkKeeps
        (warehouse.pushGraph direction)
        (found => found ∈ [next, ..fronts])
        (from listed to weight edge => Inr (pushEdgeFront warehouse direction from to weight edge))
        source
        path
        cell
        walked
        atSource)

--| An edge of the push graph leads to a cell some box moves into: the cell
--| it leaves is no wall, so the edge goes to the front of a box covering it,
--| which is one of the boxes.
theorem pushEdgeFront ∀ (warehouse: Warehouse) (direction: Direction) (from to: Cell) (weight: Nat)
    (edge: (to, weight) ∈ (warehouse.pushGraph direction).edges from):
    to ∈ warehouse.boxes.toList.flatMap (box => frontOf box direction) :=
  let (Both neighbour isOne) := (InfiniteGraph.walkFromNeighbours _ from to weight).forward edge
  match wall: warehouse.walls.contains from with
    | False =>
      List.anyElim
        (box => to ∈ frontOf box direction)
        (to ∈ warehouse.boxes.toList.flatMap (box => frontOf box direction))
        (warehouse.boxesAt from)
        (List.memFlatMapElim (box => frontOf box direction) to (warehouse.boxesAt from) neighbour)
        (box found front =>
          let boxed := (inBoxesAtCovers warehouse box from found).left
          List.memFlatMapIntro
            (box => frontOf box direction)
            box
            to
            warehouse.boxes.toList
            ((Set.memToList warehouse.boxes box).backward boxed)
            front)

--| What `pushedBoxes` returns: its boxes move only into free cells, and the
--| robot's next cell is free. The cells found are closed under the push
--| graph's edges and none is a wall, and every box covering one is pushed.
theorem pushedOk ∀ (warehouse: Warehouse) (direction: Direction) (group: Set Cell)
    (pushed: warehouse.pushedBoxes direction = Some group):
    (GroupOk warehouse direction group) ∧ (Clear warehouse group (warehouse.robot.step direction)) :=
  let next := warehouse.robot.step direction
  let graph := warehouse.pushGraph direction
  let (cells, found) := pushCellsFound warehouse direction
  let reached := InfiniteGraph.reachableAtMostSome graph [next] (2 * warehouse.boxes.size + 1) cells found
  match walled: cells.toList.any (cell => cell ∈ warehouse.walls) with
    | True => (Option.noneNotSome group (rewrite found, walled at pushed then pushed)).impossible
    | False =>
      let same: (cells.toList.flatMap warehouse.boxesAt).toSet = group :=
        Option.someInjective (rewrite found, walled at pushed then pushed)
      let clear: ∀ (cell ∈ cells) => Clear warehouse group cell := cell held =>
        Both
          (Bool.falseOfNotTrue _ (wall =>
            Bool.trueNotFalse
              (Eq.trans
                (Eq.flipped
                  (List.anyOfMem cells.toList
                    (other => other ∈ warehouse.walls)
                    cell
                    wall
                    ((Set.memToList cells cell).backward held)))
                walled)))
          (box boxed covers =>
            rewrite <- same then
              (Set.containsFromListIff (cells.toList.flatMap warehouse.boxesAt) box).backward
                (List.memFlatMapIntro warehouse.boxesAt cell box cells.toList
                  ((Set.memToList cells cell).backward held)
                  (coversInBoxesAt warehouse box cell boxed covers)))
      let ok: GroupOk warehouse direction group := box held =>
        let listed: box ∈ cells.toList.flatMap warehouse.boxesAt :=
          (Set.containsFromListIff (cells.toList.flatMap warehouse.boxesAt) box).forward
            (rewrite <- same at held then held)
        List.anyElim
          (cell => box ∈ warehouse.boxesAt cell)
          ((box ∈ warehouse.boxes) ∧ (∀ (front ∈ frontOf box direction) => Clear warehouse group front))
          cells.toList
          (List.memFlatMapElim warehouse.boxesAt box cells.toList listed)
          (cell member covering =>
            let cellHeld := (Set.memToList cells cell).forward member
            Both (inBoxesAtCovers warehouse box cell covering).left (front inFront =>
              let open: warehouse.walls.contains cell = False := (clear cell cellHeld).left
              let neighbour: front ∈ warehouse.boxesAt cell |> .flatMap (other => frontOf other direction) :=
                List.memFlatMapIntro
                  (other => frontOf other direction)
                  box
                  front
                  (warehouse.boxesAt cell)
                  covering
                  inFront
              let edge: (front, 1) ∈ graph.edges cell :=
                (InfiniteGraph.walkFromNeighbours _ cell front 1).backward
                  (Both (rewrite open then neighbour) byComputing)
              clear front
                ((reached front).backward
                  (InfiniteGraph.reachableEdge graph [next] cell ((reached cell).forward cellHeld) front 1 edge))))
      Both ok (clear next ((reached next).backward (InfiniteGraph.reachableSource graph [next] next (Inl byComputing))))

--| With nothing overlapping, a box covering a cell of another box is that
--| box.
theorem sameBox ∀ (warehouse: Warehouse)
    (separate: WideSeparate warehouse) (box other cell: Cell)
    (boxed: box ∈ warehouse.boxes)
    (otherBoxed: other ∈ warehouse.boxes)
    (covers: Covers other cell)
    (own: cell ∈ cellsOf box):
    other = box :=
  let noneRight := separate.right.left
  match own with
    | Inl atBox =>
      match covers with
        | Inl atOther => Eq.trans atOther atBox.flipped
        | Inr (Inl rightOfOther) =>
          Void.impossible
            (Bool.trueNotFalse
              (Eq.trans
                (Eq.flipped (rewrite Eq.trans rightOfOther atBox.flipped then boxed))
                (noneRight other otherBoxed)))
        | Inr (Inr none) => none.impossible
    | Inr (Inl rightOfBox) =>
      match covers with
        | Inl atOther =>
          Void.impossible
            (Bool.trueNotFalse
              (Eq.trans
                (Eq.flipped (rewrite Eq.trans rightOfBox atOther.flipped then otherBoxed))
                (noneRight box boxed)))
        | Inr (Inl rightOfOther) => offsetStepInjective other box Right (Eq.trans rightOfOther rightOfBox.flipped)
        | Inr (Inr none) => none.impossible
    | Inr (Inr none) => none.impossible

--| A box covering a cell a gathered box moves into is gathered too.
theorem gatheredCovers ∀ (warehouse: Warehouse) (direction: Direction)
    (separate: WideSeparate warehouse) (group: Set Cell)
    (ok: GroupOk warehouse direction group) (box: Cell)
    (held: box ∈ group) (other: Cell)
    (otherBoxed: other ∈ warehouse.boxes) (cell: Cell)
    (moved: cell ∈ cellsOf (box.step direction))
    (covers: Covers other cell):
    other ∈ group :=
  match frontOrOwn box direction cell moved with
    | Inl front => And.right (And.right (ok box held) cell front) other otherBoxed covers
    | Inr own => rewrite sameBox warehouse separate box other cell (ok box held).left otherBoxed covers own then held

--| "If this action would cause the robot or a box to move into a wall,
--| nothing moves instead": with nothing overlapping, a blocked move moves
--| nothing.
theorem blockedMovesNothing ∀ (warehouse: Warehouse) (direction: Direction)
    (separate: WideSeparate warehouse)
    (blocked: Blocked warehouse direction):
    warehouse.moveWide direction = warehouse :=
  match pushed: warehouse.pushedBoxes direction with
    | None => byComputing
    | Some group =>
      let start := pushedOk warehouse direction group pushed
      let ok := start.left
      let closed: Closed warehouse direction (box => box ∈ group) :=
        Both
          (box boxed covers => And.right start.right box boxed covers)
          (gatheredCovers warehouse direction separate group ok)
      Void.impossible
        (match blocked with
          | Inl wallNext => Bool.trueNotFalse (Eq.trans wallNext.flipped start.right.left)
          | Inr (Witness box (Both must (Witness cell (Both moved wallCell)))) =>
            let held := must (box => box ∈ group) closed
            match frontOrOwn box direction cell moved with
              | Inl front =>
                Bool.trueNotFalse (Eq.trans wallCell.flipped (And.left (And.right (ok box held) cell front)))
              | Inr own =>
                Bool.trueNotFalse (Eq.trans wallCell.flipped (And.left separate box (ok box held).left cell own)))

--| The boxes after a move of `group`: each moved box, or a box that stayed.
theorem movedOrStayed ∀ (warehouse: Warehouse) (direction: Direction) (group: Set Cell) (position: Cell)
    (held: position ∈ (warehouse.boxes.difference group).union (group.map (box => box.step direction))):
    (∃ (box ∈ group) => box.step direction = position)
      ∨ ((position ∈ warehouse.boxes) ∧ (group.contains position = False)) :=
  Bool.orElim
    (Eq.trans
      (Eq.flipped (Set.containsUnion (warehouse.boxes.difference group) position (group.map (.step direction))))
      held)
    (stayed => Inr (stayedElim warehouse group position stayed))
    (moved => Inl (Iff.forward (Set.containsMap group (.step direction) position) moved))

--| A box that stayed was a box and wasn't gathered.
theorem stayedElim ∀ (warehouse: Warehouse) (group: Set Cell) (position: Cell)
    (stayed: position ∈ warehouse.boxes.difference group):
    (position ∈ warehouse.boxes) ∧ (group.contains position = False) :=
  let both: (position ∈ warehouse.boxes ∧ position ∉ group) = True :=
    rewrite <- Set.containsDifference warehouse.boxes position group then stayed
  Both both.left
    (Bool.falseOfNotTrue (position ∈ group) (gathered => Bool.falseNotTrue (rewrite gathered at both.right)))

--| "Boxes can be aligned such that they directly push two other boxes at
--| once", but never onto a box that stays: with nothing overlapping, a move
--| keeps the number of boxes.
theorem moveWideCount ∀ (warehouse: Warehouse) (direction: Direction)
    (separate: WideSeparate warehouse):
    boxCount (warehouse.moveWide direction) = boxCount warehouse :=
  match pushed: warehouse.pushedBoxes direction with
    | None => byComputing
    | Some group =>
      let ok := And.left (pushedOk warehouse direction group pushed)
      let moved := group.map (.step direction)
      let stayed := warehouse.boxes.difference group
      let apart: ∀ (position ∈ stayed) => moved.contains position = False := position inStayed =>
        inMoved =>
          match Iff.forward (Set.containsMap group (.step direction) position) inMoved with
            | Witness box (Both held stepped) =>
              match stayedElim warehouse group position inStayed with
                | Both boxed notGathered =>
                  Bool.trueNotFalse
                    (Eq.trans
                      (Eq.flipped
                        (gatheredCovers warehouse direction separate group ok box held position boxed position
                          (Inl stepped)
                          (coversSelf position)))
                      notGathered)
      arithmetic [
        Set.sizeUnionDisjoint stayed moved apart,
        Set.sizeMapInjective group (.step direction) (x y inX inY same => offsetStepInjective x y direction same),
        Set.sizeDifferenceSubset warehouse.boxes group (box held => (ok box held).left)
      ]

--| A box covers its own cell, and the one to its right.
theorem coversSelf ∀ (box: Cell): Covers box box := Inl byComputing

theorem coversRight ∀ (box: Cell): Covers box (box.step Right) := Inr (Inl byComputing)

--| With nothing overlapping before a move, nothing overlaps after it: no box
--| on a wall or on another box, and the robot never on either.
@[allow "conjunction-record"] -- a proposition record would change the statement's type; the conjunction is the shape its users destructure
theorem moveWideSeparate ∀ (warehouse: Warehouse) (direction: Direction)
    (separate: WideSeparate warehouse):
    WideSeparate (warehouse.moveWide direction) :=
  match pushed: warehouse.pushedBoxes direction with
    | None => separate
    | Some group =>
      let next := warehouse.robot.step direction
      let start := pushedOk warehouse direction group pushed
      let ok := start.left
      let clearNext := start.right
      let offWalls := separate.left
      let noneRight := separate.right.left
      let robotNotBoxed := separate.right.right.right.left
      let robotNotRight := separate.right.right.right.right
      let after := (position: Cell) =>
        (held: position ∈ (warehouse.boxes.difference group) ∪ (group.map (.step direction))) =>
          movedOrStayed warehouse direction group position held
      -- A box that stayed can't cover a cell a gathered box moves into.
      let stayedClear := (box: Cell) =>
        (held: box ∈ group) =>
          (other: Cell) =>
            (boxed: other ∈ warehouse.boxes) =>
              (stays: group.contains other = False) =>
                (cell: Cell) =>
                  (moved: cell ∈ cellsOf (box.step direction)) =>
                    (covers: Covers other cell) =>
                      Bool.trueNotFalse
                        (Eq.trans
                          (Eq.flipped
                            (gatheredCovers warehouse direction separate group ok box held other boxed cell moved
                                covers))
                          stays)
      Both
        (box held cell own =>
          match after box held with
            | Inl (Witness moved (Both inGroup stepped)) =>
              match frontOrOwn moved direction cell (rewrite <- stepped at own) with
                | Inl front => And.left (And.right (ok moved inGroup) cell front)
                | Inr ownBefore => offWalls moved (ok moved inGroup).left cell ownBefore
            | Inr (Both boxed stays) => offWalls box boxed cell own)
        (Both
          (box held =>
            Bool.falseOfNotTrue _ (heldRight =>
              match after box held with
                | Inl (Witness moved (Both inGroup stepped)) =>
                  match after (box.step Right) heldRight with
                    | Inl (Witness movedRight (Both inGroupRight steppedRight)) =>
                      let besides: movedRight = moved.step Right :=
                        offsetStepInjective movedRight
                          (moved.step Right)
                          direction
                          (calc movedRight.step direction
                            _ = box.step Right := steppedRight
                            _ = (moved.step direction).step Right :=
                              Eq.flipped (Eq.cong (here => Offset.step here Right) stepped)
                            _ = (moved.step Right).step direction := offsetStepComm moved direction Right)
                      Bool.trueNotFalse
                        (Eq.trans
                          (Eq.flipped (rewrite besides at And.left (ok movedRight inGroupRight)))
                          (noneRight moved (ok moved inGroup).left))
                    | Inr (Both boxedRight staysRight) =>
                      stayedClear moved inGroup
                        (box.step Right)
                        boxedRight
                        staysRight
                        (box.step Right)
                        (Inr (Inl (Eq.cong (here => Offset.step here Right) stepped)))
                        (coversSelf (box.step Right))
                | Inr (Both boxed stays) =>
                  match after (box.step Right) heldRight with
                    | Inl (Witness movedRight (Both inGroupRight steppedRight)) =>
                      stayedClear movedRight inGroupRight box boxed stays
                        (movedRight.step direction)
                        (Inl byComputing)
                        (rewrite steppedRight then coversRight box)
                    | Inr (Both boxedRight staysRight) =>
                      Bool.trueNotFalse (Eq.trans boxedRight.flipped (noneRight box boxed))))
          (Both clearNext.left
            (Both
              (Bool.falseOfNotTrue _ (heldNext =>
                match after next heldNext with
                  | Inl (Witness moved (Both inGroup stepped)) =>
                    let atRobot: moved = warehouse.robot := offsetStepInjective moved warehouse.robot direction stepped
                    Bool.trueNotFalse
                      (Eq.trans (Eq.flipped (rewrite atRobot at And.left (ok moved inGroup))) robotNotBoxed)
                  | Inr (Both boxed stays) =>
                    Bool.trueNotFalse (Eq.trans (Eq.flipped (And.right clearNext next boxed (coversSelf next))) stays)))
              (Bool.falseOfNotTrue _ (heldLeft =>
                match after (next.step Left) heldLeft with
                  | Inl (Witness moved (Both inGroup stepped)) =>
                    let rightOfMoved: (moved.step Right).step direction = next := calc (moved.step Right).step direction
                      _ = (moved.step direction).step Right := Eq.flipped (offsetStepComm moved direction Right)
                      _ = (next.step Left).step Right := Eq.cong (here => Offset.step here Right) stepped
                      _ = next := offsetStepOpposite next Left
                    let atRobot: moved.step Right = warehouse.robot :=
                      offsetStepInjective (moved.step Right) warehouse.robot direction rightOfMoved
                    let leftOfRobot: warehouse.robot.step Left = moved :=
                      rewrite <- atRobot then offsetStepOpposite moved Right
                    Bool.trueNotFalse
                      (Eq.trans (Eq.flipped (rewrite <- leftOfRobot at And.left (ok moved inGroup))) robotNotRight)
                  | Inr (Both boxed stays) =>
                    Bool.trueNotFalse
                      (Eq.trans
                        (Eq.flipped
                          (And.right clearNext (next.step Left) boxed (Inr (Inl (offsetStepOpposite next Left)))))
                        stays))))))

--| "Boxes are now twice as wide": with nothing overlapping, every `[` has
--| its `]`.
@[allow "conjunction-record"] -- a proposition record would change the statement's type; the conjunction is the shape its users destructure
theorem wholeOfSeparate ∀ (warehouse: Warehouse) (separate: WideSeparate warehouse): Whole warehouse := position =>
  let offWalls := separate.left
  let noneRight := separate.right.left
  let robotNotBoxed := separate.right.right.right.left
  let robotNotRight := separate.right.right.right.right
  let right := position.step Right
  -- The tile right of a box is its `]`.
  let rightOfBox := (boxed: position ∈ warehouse.boxes) =>
    match atRobot: right == warehouse.robot with
      | True =>
        let leftOfRobot: warehouse.robot.step Left = position :=
          rewrite <- atRobot.read then offsetStepOpposite position Right
        Void.impossible (Bool.trueNotFalse (Eq.trans (rewrite <- leftOfRobot at boxed).flipped robotNotRight))
      | False =>
        (rewrite atRobot,
            offWalls position boxed right (Inr (Inl byComputing)),
            noneRight position boxed,
            offsetStepOpposite position Right,
            boxed: wideTile warehouse right = BoxRight)
  {
    forward = isLeft =>
      match atRobot: position == warehouse.robot with
        | False =>
          match wall: warehouse.walls.contains position with
            | False =>
              match boxed: warehouse.boxes.contains position with
                | True => rightOfBox byComputing
                | False =>
                  match boxedLeft: warehouse.boxes.contains (position.step Left) with
                    | False => cases,
    backward = isRight =>
      match rightAtRobot: right == warehouse.robot with
        | False =>
          match rightWall: warehouse.walls.contains right with
            | False =>
              match rightBoxed: warehouse.boxes.contains right with
                | False =>
                  match boxedLeft: warehouse.boxes.contains (right.step Left) with
                    | True =>
                      let boxed: position ∈ warehouse.boxes := rewrite offsetStepOpposite position Right at boxedLeft
                      let notRobot: (position == warehouse.robot) = False := Bool.falseOfNotTrue _ (atRobot =>
                        Bool.trueNotFalse (Eq.trans (rewrite atRobot.read at boxed).flipped robotNotBoxed))
                      rewrite notRobot, offWalls position boxed position (Inl byComputing), boxed
  }

--| A move in the wide warehouse never moves a wall.
theorem moveWideWalls ∀ (warehouse: Warehouse) (direction: Direction):
    (warehouse.moveWide direction).walls = warehouse.walls :=
  match warehouse.pushedBoxes direction with | Some _ | None => byComputing

--| After every move: the walls are where they were, nothing overlaps if
--| nothing did at the start (so the robot is never on a wall or a box), and
--| every box is whole.
theorem moveAllWideWalls ∀ (warehouse: Warehouse) (moves: List Direction):
    (warehouse.moveAllWide moves).walls = warehouse.walls :=
  match moves with
    | [] => byComputing
    | [move, ..rest] => Eq.trans (moveAllWideWalls (warehouse.moveWide move) rest) (moveWideWalls warehouse move)

theorem moveAllWideSeparate ∀ (warehouse: Warehouse) (moves: List Direction)
    (separate: WideSeparate warehouse):
    WideSeparate (warehouse.moveAllWide moves) :=
  match moves with
    | [] => separate
    | [move, ..rest] => moveAllWideSeparate (warehouse.moveWide move) rest (moveWideSeparate warehouse move separate)

theorem moveAllWideWhole ∀ (warehouse: Warehouse) (moves: List Direction)
    (separate: WideSeparate warehouse):
    Whole (warehouse.moveAllWide moves) :=
  wholeOfSeparate (warehouse.moveAllWide moves) (moveAllWideSeparate warehouse moves separate)

theorem moveAllWideCount ∀ (warehouse: Warehouse) (moves: List Direction)
    (separate: WideSeparate warehouse):
    boxCount (warehouse.moveAllWide moves) = boxCount warehouse :=
  match moves with
    | [] => byComputing
    | [move, ..rest] =>
      Eq.trans
        (moveAllWideCount (warehouse.moveWide move) rest (moveWideSeparate warehouse move separate))
        (moveWideCount warehouse move separate)
