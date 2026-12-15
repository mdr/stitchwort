-- expect-warning: W-MATCH-NOT-FOUND
-- SW-6994: splitting `xs` rewrites `h`'s type to mention `x` and `rest`,
-- bound after `h`. When the inner `match f x`'s arm fails wanting its
-- hidden equation, the context it is remembered by is written out with
-- `h`'s type, which has to be read back in the whole context, not at
-- `h`'s own level.
theorem zeroSum ∀ (a b: Nat) (h: a + b = 0): a = 0 := arithmetic

theorem refined ∀ (f: Nat → Nat) (xs: List Nat) (h: xs.length ≤ xs.length): f 0 ≤ f 0 := match xs with
  | [] => arithmetic
  | [x, ..rest] =>
    match f x with
      | 0 =>
        (match zeroSum (f x) 0 arithmetic with
          | _ => arithmetic)
      | _ => arithmetic
