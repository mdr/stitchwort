import Std (Bool, Decidable, Eq, Int, List, Nat, Set)
def keepIf (s: Set Nat): List Nat → List Nat
  | [] => []
  | [n, ..rest] => if n ∈ s then keepIf s rest else [n, ..keepIf s rest]
def keepAnd (s: Set Nat): List Nat → List Nat
  | [] => []
  | [n, ..rest] => if n ∈ s && n <= 5 then keepAnd s rest else [n, ..keepAnd s rest]
def grow (s: Set Nat): Nat → Nat → Nat
  | 0, n => n
  | Succ f, n => if n ∈ s then grow s f (n + 1) else n
theorem names ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => arithmetic
  | eq2IfFalse n rest h ih => arithmetic
theorem hypT ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => (let k: s.contains n = True := h; arithmetic)
  | eq2IfFalse n rest h ih => arithmetic
theorem hypF ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => arithmetic
  | eq2IfFalse n rest h ih => (let k: s.contains n = False := h; arithmetic)
theorem hypFrw ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => arithmetic
  | eq2IfFalse n rest h ih => rewrite h then arithmetic
theorem hypTrw ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => rewrite h then arithmetic
  | eq2IfFalse n rest h ih => arithmetic
theorem hypUse ∀ (s: Set Nat) (xs: List Nat) (x: Nat) (m: x ∈ keepIf s xs): x ∉ s := match induct (keepIf s xs) with
  | eq1 => cases
  | eq2IfTrue n rest h ih => ih m
  | eq2IfFalse n rest h ih =>
    match m with
      | Inl same => (rewrite same then h)
      | Inr later => ih later
theorem hypUseC ∀ (s: Set Nat) (xs: List Nat) (x: Nat) (m: x ∈ keepIf s xs): x ∉ s := match induct (keepIf s xs) with
  | eq1 => cases
  | eq2IfTrue n rest h ih => ih m
  | eq2IfFalse n rest h ih =>
    match m with
      | Inl same => cases
      | Inr later => ih later
theorem hypCall ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length :=
  keepIf.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest h ih => arithmetic)
    (n rest (h: s.contains n = False) ih => arithmetic)
    xs
theorem hypCallT ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length :=
  keepIf.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest (h: s.contains n = True) ih => arithmetic)
    (n rest h ih => arithmetic)
    xs
theorem hypCallN ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length :=
  keepIf.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest h ih => arithmetic)
    (n rest (h: ¬(s.contains n = True)) ih => arithmetic)
    xs
theorem eqT ∀ (s: Set Nat) (n: Nat) (r: List Nat) (h: s.contains n = True): keepIf s [n, ..r] = keepIf s r :=
  keepIf.eq2IfTrue s n r h
theorem eqF ∀ (s: Set Nat) (n: Nat) (r: List Nat) (h: s.contains n = False): keepIf s [n, ..r] = [n, ..keepIf s r] :=
  keepIf.eq2IfFalse s n r h
theorem eq2 ∀ (s: Set Nat) (n: Nat) (r: List Nat):
    keepIf s [n, ..r] = (if n ∈ s then keepIf s r else [n, ..keepIf s r]) :=
  keepIf.eq2 s n r
theorem eq2b ∀ (s: Set Nat) (n: Nat) (r: List Nat):
    keepIf s [n, ..r] = (if s.contains n then keepIf s r else [n, ..keepIf s r]) :=
  keepIf.eq2 s n r
theorem eq2r ∀ (s: Set Nat) (n: Nat) (r: List Nat) (h: s.contains n = False): keepIf s [n, ..r] = [n, ..keepIf s r] :=
  rewrite keepIf.eq2, h
theorem andNames ∀ (s: Set Nat) (xs: List Nat): (keepAnd s xs).length ≤ xs.length := match induct (keepAnd s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => (let k: n ≤ 5 := h.right; arithmetic)
  | eq2IfFalse n rest h ih => (let k: (n ∈ s && n <= 5) = False := h; arithmetic)
theorem andHyp ∀ (s: Set Nat) (xs: List Nat): (keepAnd s xs).length ≤ xs.length := match induct (keepAnd s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => (let k: n ∈ s := h.left; arithmetic)
  | eq2IfFalse n rest h ih => arithmetic
theorem growUp ∀ (s: Set Nat) (f n: Nat): n ≤ grow s f n := match induct (grow s f n) with
  | eq1 n => arithmetic
  | eq2IfTrue f n h ih => arithmetic
  | eq2IfFalse f n h => arithmetic
theorem growStop ∀ (s: Set Nat) (f n: Nat) (lim: n ∉ s): grow s f n = n := match f with
  | 0 => byComputing
  | Succ k => cases
theorem growStopR ∀ (s: Set Nat) (f n: Nat) (lim: s.contains n = False): grow s f n = n := match f with
  | 0 => byComputing
  | Succ k => rewrite lim
