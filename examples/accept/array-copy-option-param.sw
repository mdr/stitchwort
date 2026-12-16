-- A field matched out of a parameter whose type isn't a record (`a` in
-- `Some a`) is owned when the parameter is used once: the runtime takes
-- the `Some` apart, so `push` changes `a` in place, with no W-ARRAY-COPY.
-- A caller passing a shared `Option` pays the copy of the array inside
-- (`time-array-copy-in-option.sw`).
import Std (Array, Nat, Option)

def stepOne (state: Option (Array Nat)) (i: Nat): Option (Array Nat) := match state with
  | Some a => Some (if a.size > 1000 then a else a.push i)
  | None => None
