namespace Aoc.Year2026.Day05.Proofs
import Aoc.Year2026.Day05 (..)
import Aoc.Year2026.Day05.Spec (..)
import Std (List, Nat)

theorem memReachable ∀ (buttons: List Button) (start value presses: Nat):
    value ∈ reachable buttons start presses
      ↔ ∃ (sequence: List Button) => sequence.length ≤ presses
        ∧ (∀ (button ∈ sequence) => button ∈ buttons)
        ∧ showsAfter start sequence = value :=
  match presses with
    | 0 => {
      forward = match
        | Inl same => ([], arithmetic, (button none => none.impossible), rewrite same)
        | Inr none => none.impossible,
      backward = (sequence, short, _, shows) =>
        match sequence with
          | [] => Inl (rewrite <- shows)
    }
    | Succ fewer => {
      forward = match
        | Inl same => ([], arithmetic, (button none => none.impossible), rewrite same)
        | Inr later =>
          let (button, offered, deeper) := (List.memFlatMap _ value buttons).forward later
          let (rest, short, allOffered, shows) := (memReachable buttons (button.press start) value fewer).forward deeper
          (
            [button, ..rest],
            arithmetic [short],
            (pressed member =>
              match member with
                | Inl same => rewrite <- same then offered
                | Inr pressedLater => allOffered pressed pressedLater),
            shows
          ),
      backward = (sequence, short, allOffered, shows) =>
        match sequence with
          | [] => Inl (rewrite <- shows)
          | [button, ..rest] =>
            let deeper := (memReachable buttons (button.press start) value fewer).backward (
              rest,
              arithmetic [short],
              (pressed member => allOffered pressed (Inr member)),
              shows
            )
            Inr ((List.memFlatMap _ value buttons).backward (button, allOffered button (Inl byComputing), deeper))
    }

theorem part1Correct ∀ (buttons: List Button):
    ∃ (values: List Nat) => List.Distinct values
      ∧ (∀ (value: Nat) => value ∈ values ↔ ReachableWithin buttons 3 value)
      ∧ solvePart1 buttons = values.sum :=
  let values := (reachable buttons 0 3).unique
  (
    values,
    List.distinctUnique (reachable buttons 0 3),
    value =>
      let listed := List.memUnique value (reachable buttons 0 3)
      let reached := memReachable buttons 0 value 3
      {
        forward = member => reached.forward (listed.forward member),
        backward = held => listed.backward (reached.backward held)
      },
    byComputing
  )
