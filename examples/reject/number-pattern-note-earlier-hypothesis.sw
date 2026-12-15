-- expect-error: E-TYPE-MISMATCH
-- Splitting `xs` rewrites `hp`'s type to `p [i, ..rest]`, which mentions
-- `i`, bound after `hp`. A number pattern on `i` still only tests its
-- value, so the default arm gets the note even though the goal and the
-- hypotheses bound after `i` don't mention it.
import Std (List, Nat)

def check (p: List Nat → Prop) (xs: List Nat) (hp: p xs): Nat :=
  match xs with
    | [] => 0
    | [i, ..rest] =>
      match i with
        | 0 => 0
        | n => False
