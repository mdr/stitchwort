import Std (Bool, Char, List, Map, Nat, Set, Text, auto)
def need (n: Nat) (s: Set Nat) [auto h: n ∈ s]: Nat := n
def small (n: Nat) [auto h: n ≤ 5]: Nat := n
def deep10 (n: Nat) (s: Set Nat) (h: n ≤ 5): Nat :=
  if n + 0 ∈ s then
    (if n + 1 ∈ s then
       (if n + 2 ∈ s then
          (if n + 3 ∈ s then
             (if n + 4 ∈ s then
                (if n + 5 ∈ s then
                   (if n + 6 ∈ s then
                      (if n + 7 ∈ s then (if n + 8 ∈ s then (if n + 9 ∈ s then (small n) else 9) else 8) else 7)
                    else 6)
                 else 5)
              else 4)
           else 3)
        else 2)
     else 1)
  else 0
def deepN10 (n: Nat) (s: Set Nat): Nat :=
  if n + 0 ∈ s then
    (if n + 1 ∈ s then
       (if n + 2 ∈ s then
          (if n + 3 ∈ s then
             (if n + 4 ∈ s then
                (if n + 5 ∈ s then
                   (if n + 6 ∈ s then
                      (if n + 7 ∈ s then
                         (if n + 8 ∈ s then (if n + 9 ∈ s then (need n s + need (n + 9) s) else 9) else 8)
                       else 7)
                    else 6)
                 else 5)
              else 4)
           else 3)
        else 2)
     else 1)
  else 0
def deep20 (n: Nat) (s: Set Nat) (h: n ≤ 5): Nat :=
  if n + 0 ∈ s then
    (if n + 1 ∈ s then
       (if n + 2 ∈ s then
          (if n + 3 ∈ s then
             (if n + 4 ∈ s then
                (if n + 5 ∈ s then
                   (if n + 6 ∈ s then
                      (if n + 7 ∈ s then
                         (if n + 8 ∈ s then
                            (if n + 9 ∈ s then
                               (if n + 10 ∈ s then
                                  (if n + 11 ∈ s then
                                     (if n + 12 ∈ s then
                                        (if n + 13 ∈ s then
                                           (if n + 14 ∈ s then
                                              (if n + 15 ∈ s then
                                                 (if n + 16 ∈ s then
                                                    (if n + 17 ∈ s then
                                                       (if n + 18 ∈ s then (if n + 19 ∈ s then (small n) else 19)
                                                        else 18)
                                                     else 17)
                                                  else 16)
                                               else 15)
                                            else 14)
                                         else 13)
                                      else 12)
                                   else 11)
                                else 10)
                             else 9)
                          else 8)
                       else 7)
                    else 6)
                 else 5)
              else 4)
           else 3)
        else 2)
     else 1)
  else 0
def deepN20 (n: Nat) (s: Set Nat): Nat :=
  if n + 0 ∈ s then
    (if n + 1 ∈ s then
       (if n + 2 ∈ s then
          (if n + 3 ∈ s then
             (if n + 4 ∈ s then
                (if n + 5 ∈ s then
                   (if n + 6 ∈ s then
                      (if n + 7 ∈ s then
                         (if n + 8 ∈ s then
                            (if n + 9 ∈ s then
                               (if n + 10 ∈ s then
                                  (if n + 11 ∈ s then
                                     (if n + 12 ∈ s then
                                        (if n + 13 ∈ s then
                                           (if n + 14 ∈ s then
                                              (if n + 15 ∈ s then
                                                 (if n + 16 ∈ s then
                                                    (if n + 17 ∈ s then
                                                       (if n + 18 ∈ s then
                                                          (if n + 19 ∈ s then (need n s + need (n + 19) s) else 19)
                                                        else 18)
                                                     else 17)
                                                  else 16)
                                               else 15)
                                            else 14)
                                         else 13)
                                      else 12)
                                   else 11)
                                else 10)
                             else 9)
                          else 8)
                       else 7)
                    else 6)
                 else 5)
              else 4)
           else 3)
        else 2)
     else 1)
  else 0
def body30 (xs: List Nat) (s: Set Nat): List Nat := xs.map (n =>
  let v0 := if n + 0 ∈ s then n % (0 + 1) else 0
  let v1 := if n + 1 ∈ s then n % (1 + 1) else 1
  let v2 := if n + 2 ∈ s then n % (2 + 1) else 2
  let v3 := if n + 3 ∈ s then n % (3 + 1) else 3
  let v4 := if n + 4 ∈ s then n % (4 + 1) else 4
  let v5 := if n + 5 ∈ s then n % (5 + 1) else 5
  let v6 := if n + 6 ∈ s then n % (6 + 1) else 6
  let v7 := if n + 7 ∈ s then n % (7 + 1) else 7
  let v8 := if n + 8 ∈ s then n % (8 + 1) else 8
  let v9 := if n + 9 ∈ s then n % (9 + 1) else 9
  let v10 := if n + 10 ∈ s then n % (10 + 1) else 10
  let v11 := if n + 11 ∈ s then n % (11 + 1) else 11
  let v12 := if n + 12 ∈ s then n % (12 + 1) else 12
  let v13 := if n + 13 ∈ s then n % (13 + 1) else 13
  let v14 := if n + 14 ∈ s then n % (14 + 1) else 14
  let v15 := if n + 15 ∈ s then n % (15 + 1) else 15
  let v16 := if n + 16 ∈ s then n % (16 + 1) else 16
  let v17 := if n + 17 ∈ s then n % (17 + 1) else 17
  let v18 := if n + 18 ∈ s then n % (18 + 1) else 18
  let v19 := if n + 19 ∈ s then n % (19 + 1) else 19
  let v20 := if n + 20 ∈ s then n % (20 + 1) else 20
  let v21 := if n + 21 ∈ s then n % (21 + 1) else 21
  let v22 := if n + 22 ∈ s then n % (22 + 1) else 22
  let v23 := if n + 23 ∈ s then n % (23 + 1) else 23
  let v24 := if n + 24 ∈ s then n % (24 + 1) else 24
  let v25 := if n + 25 ∈ s then n % (25 + 1) else 25
  let v26 := if n + 26 ∈ s then n % (26 + 1) else 26
  let v27 := if n + 27 ∈ s then n % (27 + 1) else 27
  let v28 := if n + 28 ∈ s then n % (28 + 1) else 28
  let v29 := if n + 29 ∈ s then n % (29 + 1) else 29
  v0
    + v1
    + v2
    + v3
    + v4
    + v5
    + v6
    + v7
    + v8
    + v9
    + v10
    + v11
    + v12
    + v13
    + v14
    + v15
    + v16
    + v17
    + v18
    + v19
    + v20
    + v21
    + v22
    + v23
    + v24
    + v25
    + v26
    + v27
    + v28
    + v29)
def guards (n: Nat) (s: Set Nat) (h: n ≤ 5): Nat := match n with
  | k if k + 0 ∈ s => small k
  | k if k + 1 ∈ s => small k
  | k if k + 2 ∈ s => small k
  | k if k + 3 ∈ s => small k
  | k if k + 4 ∈ s => small k
  | k if k + 5 ∈ s => small k
  | k if k + 6 ∈ s => small k
  | k if k + 7 ∈ s => small k
  | k if k + 8 ∈ s => small k
  | k if k + 9 ∈ s => small k
  | k if k + 10 ∈ s => small k
  | k if k + 11 ∈ s => small k
  | k if k + 12 ∈ s => small k
  | k if k + 13 ∈ s => small k
  | k if k + 14 ∈ s => small k
  | k if k + 15 ∈ s => small k
  | k if k + 16 ∈ s => small k
  | k if k + 17 ∈ s => small k
  | k if k + 18 ∈ s => small k
  | k if k + 19 ∈ s => small k
  | k if k + 20 ∈ s => small k
  | k if k + 21 ∈ s => small k
  | k if k + 22 ∈ s => small k
  | k if k + 23 ∈ s => small k
  | k if k + 24 ∈ s => small k
  | k if k + 25 ∈ s => small k
  | k if k + 26 ∈ s => small k
  | k if k + 27 ∈ s => small k
  | k if k + 28 ∈ s => small k
  | k if k + 29 ∈ s => small k
  | k => small k
