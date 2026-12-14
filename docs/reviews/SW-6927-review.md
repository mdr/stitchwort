# SW-6927 review (Opus, 14 Dec 2026): merge with small fixes

Stage 4a: a record literal finds an omitted proof field. No soundness problem; nothing newly accepted that should be an error.

Fixes before merge:
- records.rs:1524 comment ("a field `x: a` is never one whatever `a` is") is wrong when `a : Prop` is a parameter; reword.
- `debug_assert!(is_proof_field(..))` in the defaults.rs:710 branch and the records.rs:1489 closure (only reached for proof fields today; nothing enforces it).
- Tests: the record-with-defaults path of `literal` (records.rs:1484-1492, the old `unreachable!`), e.g. `type R = { n: Nat := 1, p: n ≠ 0 }` with `{}`; fields out of order and dependent (`{ first, items = xs }`); a goal holding an unknown solved later, plus a reject giving E-AUTO-STUCK; a goal about a parameter (`type Pos (n: Nat) = { ok: n ≠ 0 }`, `def p: Pos 3 := {}`).

Follow-ups:
- The obligation made at records.rs:1544 (goal with unknowns) doesn't name the field; E-AUTO-FALSE there loses ", so `field` can't be filled". Set `auto_call` or a note.
- Untyped literal `{ letters = … }` with the proof omitted gives E-CANNOT-INFER "no record type in scope has exactly these fields" (with_field_names, records.rs:1089), now misleading: allow omitted proof fields in that rule (scope) or add a note.
- `Square (side := 1)` doesn't find the proof though `Square { side = 1 }` does; make the forms agree.
