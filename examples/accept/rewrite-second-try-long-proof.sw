-- A `rewrite`'s second try, which takes the place as written, may take as many
-- steps as the first and a fixed number more. The arms under the `match`es
-- fail in the first, and are known to where the `match` around them is
-- checked another way: the steps not taken again count, or the second try
-- would run out among the `more`s (SW-8326).

import Std (List, Nat, Bool)

def burn (n: Nat): Nat := match n with
  | 0 => 0
  | Succ k => burn k

def Same (left right: Nat): Prop := left = right

theorem secondTry ∀ (a b c: Bool) (x y: Nat) (xs ys: List Nat)
    (given: [x, ..xs].sum + y = [y, ..ys].sum + x):
    Same xs.sum ys.sum :=
  rewrite List.sumCons, List.sumCons at given then
    let whole: Same xs.sum ys.sum := match a with
      | False => arithmetic
      | True =>
        let stepa := given
        match b with
          | False => arithmetic
          | True =>
            let stepb := given
            match c with
              | False => arithmetic
              | True =>
                let stepc := given
                let first: burn 9000 = 0 := byComputing
                let fact: xs.sum = ys.sum := arithmetic
                let more1: (xs.sum * 2 + 1) * 3 + x + y = (ys.sum + ys.sum + 1) * 3 + y + x := arithmetic
                let more2: (xs.sum * 2 + 2) * 3 + x + y = (ys.sum + ys.sum + 2) * 3 + y + x := arithmetic
                let more3: (xs.sum * 2 + 3) * 3 + x + y = (ys.sum + ys.sum + 3) * 3 + y + x := arithmetic
                let more4: (xs.sum * 2 + 4) * 3 + x + y = (ys.sum + ys.sum + 4) * 3 + y + x := arithmetic
                let more5: (xs.sum * 2 + 5) * 3 + x + y = (ys.sum + ys.sum + 5) * 3 + y + x := arithmetic
                let more6: (xs.sum * 2 + 6) * 3 + x + y = (ys.sum + ys.sum + 6) * 3 + y + x := arithmetic
                let more7: (xs.sum * 2 + 7) * 3 + x + y = (ys.sum + ys.sum + 7) * 3 + y + x := arithmetic
                let more8: (xs.sum * 2 + 8) * 3 + x + y = (ys.sum + ys.sum + 8) * 3 + y + x := arithmetic
                let more9: (xs.sum * 2 + 9) * 3 + x + y = (ys.sum + ys.sum + 9) * 3 + y + x := arithmetic
                let more10: (xs.sum * 2 + 10) * 3 + x + y = (ys.sum + ys.sum + 10) * 3 + y + x := arithmetic
                let more11: (xs.sum * 2 + 11) * 3 + x + y = (ys.sum + ys.sum + 11) * 3 + y + x := arithmetic
                let more12: (xs.sum * 2 + 12) * 3 + x + y = (ys.sum + ys.sum + 12) * 3 + y + x := arithmetic
                let more13: (xs.sum * 2 + 13) * 3 + x + y = (ys.sum + ys.sum + 13) * 3 + y + x := arithmetic
                let more14: (xs.sum * 2 + 14) * 3 + x + y = (ys.sum + ys.sum + 14) * 3 + y + x := arithmetic
                let more15: (xs.sum * 2 + 15) * 3 + x + y = (ys.sum + ys.sum + 15) * 3 + y + x := arithmetic
                let more16: (xs.sum * 2 + 16) * 3 + x + y = (ys.sum + ys.sum + 16) * 3 + y + x := arithmetic
                let more17: (xs.sum * 2 + 17) * 3 + x + y = (ys.sum + ys.sum + 17) * 3 + y + x := arithmetic
                let more18: (xs.sum * 2 + 18) * 3 + x + y = (ys.sum + ys.sum + 18) * 3 + y + x := arithmetic
                let more19: (xs.sum * 2 + 19) * 3 + x + y = (ys.sum + ys.sum + 19) * 3 + y + x := arithmetic
                let more20: (xs.sum * 2 + 20) * 3 + x + y = (ys.sum + ys.sum + 20) * 3 + y + x := arithmetic
                fact
    whole
