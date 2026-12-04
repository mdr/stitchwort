--| How many calls `Option`'s helpers make (docs/syntax.md, "Time
--| functions").
-- A file of its own, so that programs that never name a time function
-- don't make these.

--| `Option.getOrElse` is one call, whether there is a value or not.
theorem Option.getOrElseTimeIs ∀ (option: Option a) (fallback: a): Option.getOrElse.time option fallback = 1 :=
  match option with
    | None => byComputing
    | Some _ => byComputing

test "Option.getOrElseTimeIs" := Option.getOrElse.time (None: Option Nat) 3 == 1 ∧ Option.getOrElse.time (Some 4) 3 == 1
