namespace Aoc.Year2026.Day05.Proofs
import Aoc.Year2026.Day05 (..)
import Aoc.Year2026.Day05.Spec (..)
import Std (Decidable, Graph, Iff, List, Nat, Set)

-- The lemmas below take the screen's limit as a variable, not `displayLimit`: with the number itself,
-- checking them makes the checker compute every comparison with it (SW-6074).

def pressBelow (limit: Nat) (button: Button) (value: Nat): Nat :=
  if button.press value < limit then button.press value else value

def graphBelow (limit: Nat) (buttons: List Button): Graph Nat := (buttonGraph buttons).restrictTo (0 ..< limit)

theorem pressBelowFits ∀ (limit: Nat) (button: Button) (value: Nat)
    (fits: button.press value < limit):
    pressBelow limit button value = button.press value :=
  Decidable.elimEq _ _ _ _ (_ => byComputing) (overflows => (overflows fits).impossible)

theorem pressBelowOverflows ∀ (limit: Nat) (button: Button) (value: Nat)
    (overflows: ¬(button.press value < limit)):
    pressBelow limit button value = value :=
  Decidable.elimEq _ _ _ _ (fits => (overflows fits).impossible) (_ => byComputing)

theorem edgeBelow ∀ (limit: Nat) (buttons: List Button) (value next weight: Nat):
    ((next, weight) ∈ (graphBelow limit buttons).edges value)
      ↔ ((∃ (button ∈ buttons) => button.press value = next) ∧ (weight = 1) ∧ (next < limit)) :=
  let edge := Graph.fromNeighboursEdge (value => buttons.map (.press value)) (0 ..< limit) value next weight
  {
    forward = held =>
      let (pressed, isOne, listed) := edge.forward held
      (List.memMapElim (.press value) next buttons pressed, isOne, ((List.memRange next 0 limit).forward listed).right),
    backward = (Witness button (Both offered same), isOne, fits) =>
      edge.backward (
        rewrite <- same then List.memMap buttons button offered (.press value),
        isOne,
        (List.memRange next 0 limit).backward (arithmetic, fits)
      )
  }

theorem walkPresses ∀ (limit: Nat) (buttons: List Button) (start: Nat) (path: List (Nat, Nat))
    (finish: Nat) (walked: (graphBelow limit buttons).Walk start path finish):
    ∃ (sequence: List Button) => sequence ⊆ buttons
      ∧ sequence.foldLeft start (value button => pressBelow limit button value) = finish :=
  match path with
    | [] => ([], (button none => none.impossible), walked)
    | [(next, weight), ..rest] =>
      let (edge, onward) := walked
      let (Witness button (Both offered pressed), _, fits) := (edgeBelow limit buttons start next weight).forward edge
      let (sequence, allOffered, shows) := walkPresses limit buttons next rest finish onward
      let shown: pressBelow limit button start = next :=
        rewrite pressBelowFits limit button start (rewrite pressed then fits) then pressed
      (
        [button, ..sequence],
        (other member =>
          match member with
            | Inl same => rewrite <- same then offered
            | Inr later => allOffered other later),
        rewrite <- shown at shows then shows
      )

theorem pressesWalk ∀ (limit: Nat) (buttons: List Button) (start: Nat) (sequence: List Button) (finish: Nat)
    (allOffered: sequence ⊆ buttons)
    (shows: sequence.foldLeft start (value button => pressBelow limit button value) = finish):
    ∃ (path: List (Nat, Nat)) => (graphBelow limit buttons).Walk start path finish :=
  match sequence with
    | [] => ([], shows)
    | [button, ..rest] =>
      let (path, walked) :=
        pressesWalk limit buttons
          (pressBelow limit button start)
          rest
          finish
          (other member => allOffered other (Inr member))
          shows
      if fits: button.press start < limit then
        let shown := pressBelowFits limit button start fits
        let edge := (edgeBelow limit buttons start (button.press start) 1).backward (
          Witness button (Both (allOffered button (Inl byComputing)) byComputing),
          byComputing,
          fits
        )
        ([(button.press start, 1), ..path], (edge, rewrite shown at walked then walked))
      else
        let stays := pressBelowOverflows limit button start fits
        (path, rewrite stays at walked then walked)

theorem pressOnScreenBelow ∀ (button: Button) (value: Nat):
    button.pressOnScreen value = pressBelow displayLimit button value :=
  byComputing

theorem showsOnScreenBelow ∀ (start: Nat) (sequence: List Button):
    showsOnScreenAfter start sequence
      = sequence.foldLeft start (value button => pressBelow displayLimit button value) :=
  match sequence with
    | [] => byComputing
    | [button, ..rest] =>
      let onward := showsOnScreenBelow (button.pressOnScreen start) rest
      rewrite pressOnScreenBelow button start at onward then onward

theorem part2Sum ∀ (buttons: List Button):
    solvePart2 buttons = (((buttonGraph buttons).restrictTo (0 ..< displayLimit)).reachable [0]).toList.sum :=
  let reached := ((buttonGraph buttons).restrictTo (0 ..< displayLimit)).reachable [0]
  calc solvePart2 buttons
    _ = reached.sumBy (key => key) := byComputing
    _ = reached.toList.sumBy (key => key) := Set.sumByToList reached (key => key)
    _ = reached.toList.sum := Std.Eq.flipped (List.sumIsSumBy reached.toList)

theorem membersBelow ∀ (limit: Nat) (buttons: List Button) (value: Nat):
    value ∈ ((graphBelow limit buttons).reachable [0]).toList
      ↔ ∃ (sequence: List Button) => sequence ⊆ buttons
        ∧ sequence.foldLeft 0 (value button => pressBelow limit button value) = value :=
  let graph := graphBelow limit buttons
  let reached := graph.reachable [0]
  let listed: (value ∈ reached.toList) ↔ (value ∈ reached) := Set.memToList reached value
  let found: (value ∈ reached) ↔ graph.Reachable [0] value := Graph.reachableIff graph [0] value
  {
    forward = member =>
      let Witness source (Witness path (Both isSource walked)) := found.forward (listed.forward member)
      let zero: 0 = source := match isSource with
        | Inl same => same
        | Inr none => none.impossible
      walkPresses limit buttons 0 path value (rewrite <- zero at walked then walked),
    backward = (sequence, allOffered, shows) =>
      let (path, walked) := pressesWalk limit buttons 0 sequence value allOffered shows
      listed.backward (found.backward (Witness 0 (Witness path (Both (Inl byComputing) walked))))
  }

theorem onScreenBelow ∀ (buttons: List Button) (value: Nat):
    (∃ (sequence: List Button) => sequence ⊆ buttons
      ∧ sequence.foldLeft 0 (value button => pressBelow displayLimit button value) = value)
      ↔ ReachableOnScreen buttons value :=
  {
    forward = (sequence, allOffered, shows) => (sequence, allOffered, rewrite showsOnScreenBelow 0 sequence then shows),
    backward = (sequence, allOffered, shows) =>
      (sequence, allOffered, rewrite <- showsOnScreenBelow 0 sequence then shows)
  }

theorem part2Members ∀ (buttons: List Button) (value: Nat):
    value ∈ (((buttonGraph buttons).restrictTo (0 ..< displayLimit)).reachable [0]).toList
      ↔ ReachableOnScreen buttons value :=
  Iff.trans (membersBelow displayLimit buttons value) (onScreenBelow buttons value)

theorem part2Correct ∀ (buttons: List Button):
    ∃ (values: List Nat) => List.Distinct values
      ∧ (∀ (value: Nat) => value ∈ values ↔ ReachableOnScreen buttons value)
      ∧ solvePart2 buttons = values.sum :=
  let reached := ((buttonGraph buttons).restrictTo (0 ..< displayLimit)).reachable [0]
  (reached.toList, Set.toListDistinct reached, part2Members buttons, part2Sum buttons)
