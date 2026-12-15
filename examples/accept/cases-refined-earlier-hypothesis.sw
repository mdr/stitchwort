-- SW-6995: splitting `xs` rewrites `hp`'s type to `p [i, ..rest]`, which
-- mentions `i` and `rest`, bound after `hp`. `cases` takes `h` apart into
-- `n = m` and puts `n` in place of `m` in every hypothesis that mentions it:
-- `hp`, `i` and `rest` among them. Their copies are bound so that each type
-- mentions only copies before it (`i` and `rest` before `hp`), not in
-- context order, where `hp`'s copy came first and named copies not yet
-- bound (a panic).
import Std (Fin, List, Nat, Option)

theorem refinedCopy ∀ (n m: Nat)
    (xs: List (Fin m))
    (p: List (Fin m) → Prop) (hp: p xs) (q: Nat → Prop) (hq: q m)
    (h: Some n = Some m):
    q n :=
  match xs with
    | [] => cases
    | [i, ..rest] => cases
