-- `() => e` where nothing has said its type yet: its parameter is a `()`, so
-- it needs nothing written, wherever it stands (SW-8998). Two of the same are
-- equal by computing, as they are at the top of a side
-- (thunks-in-one-form.sw).
import Std (Nat, Option)

def three (n: Nat): Nat := n

theorem inOption ∀ (n: Nat): Some (() => three n) = Some (() => three n) := byComputing

theorem inOptions ∀ (n: Nat): Some (Some (() => three n)) = Some (Some (() => three n)) := byComputing

theorem inList ∀ (n: Nat): [Some (() => three n)] = [Some (() => three n)] := byComputing

theorem inPair ∀ (n: Nat): (1, Some (() => three n)) = (1, Some (() => three n)) := byComputing

theorem inThunk ∀ (n: Nat): (() => () => three n) = (() => () => three n) := byComputing

theorem inThunks ∀ (n: Nat): (() => () => () => three n) = (() => () => () => three n) := byComputing

theorem inIf ∀ (n: Nat): (if n == 0 then () => 1 else () => three n) = (if n == 0 then () => 1 else () => three n) :=
  byComputing

def later (n: Nat): Nat :=
  let waiting := Some (() => () => three n)
  match waiting with
    | Some run => run () ()
    | None => 0

test "run in the end" := later 5 == 5
