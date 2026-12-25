import Std (Bool, Decidable, Eq, Int, List, Nat, Set)
def keepIf (s: Nat): List Nat → List Nat
  | [] => []
  | [n, ..rest] => if n ∈ 3 ..< s then keepIf s rest else [n, ..keepIf s rest]
def keepAnd (s: Nat): List Nat → List Nat
  | [] => []
  | [n, ..rest] => if n ∈ 3 ..< s && n <= 5 then keepAnd s rest else [n, ..keepAnd s rest]
def grow (s: Nat): Nat → Nat → Nat
  | 0, n => n
  | Succ f, n => if n ∈ 3 ..< s then grow s f (n + 1) else n
theorem names ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => arithmetic
  | eq2IfFalse n rest h ih => arithmetic
theorem hypT ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => (let k: List.inRange n 3 s = True := h; arithmetic)
  | eq2IfFalse n rest h ih => arithmetic
theorem hypF ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => arithmetic
  | eq2IfFalse n rest h ih => (let k: List.inRange n 3 s = False := h; arithmetic)
theorem hypFrw ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => arithmetic
  | eq2IfFalse n rest h ih => rewrite h then arithmetic
theorem hypTrw ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => rewrite h then arithmetic
  | eq2IfFalse n rest h ih => arithmetic
theorem hypUse ∀ (s: Nat) (xs: List Nat) (x: Nat) (m: x ∈ keepIf s xs): x ∉ 3 ..< s := match induct (keepIf s xs) with
  | eq1 => cases
  | eq2IfTrue n rest h ih => ih m
  | eq2IfFalse n rest h ih =>
    match m with
      | Inl same => (rewrite same then h)
      | Inr later => ih later
theorem hypUseC ∀ (s: Nat) (xs: List Nat) (x: Nat) (m: x ∈ keepIf s xs): x ∉ 3 ..< s := match induct (keepIf s xs) with
  | eq1 => cases
  | eq2IfTrue n rest h ih => ih m
  | eq2IfFalse n rest h ih =>
    match m with
      | Inl same => cases
      | Inr later => ih later
theorem hypCall ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length :=
  keepIf.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest h ih => arithmetic)
    (n rest (h: List.inRange n 3 s = False) ih => arithmetic)
    xs
theorem hypCallT ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length :=
  keepIf.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest (h: List.inRange n 3 s = True) ih => arithmetic)
    (n rest h ih => arithmetic)
    xs
theorem hypCallN ∀ (s: Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length :=
  keepIf.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest h ih => arithmetic)
    (n rest (h: ¬(List.inRange n 3 s = True)) ih => arithmetic)
    xs
theorem eqT ∀ (s n: Nat) (r: List Nat) (h: List.inRange n 3 s = True): keepIf s [n, ..r] = keepIf s r :=
  keepIf.eq2IfTrue s n r h
theorem eqF ∀ (s n: Nat) (r: List Nat) (h: List.inRange n 3 s = False): keepIf s [n, ..r] = [n, ..keepIf s r] :=
  keepIf.eq2IfFalse s n r h
theorem eq2 ∀ (s n: Nat) (r: List Nat): keepIf s [n, ..r] = (if n ∈ 3 ..< s then keepIf s r else [n, ..keepIf s r]) :=
  keepIf.eq2 s n r
theorem eq2b ∀ (s n: Nat) (r: List Nat):
    keepIf s [n, ..r] = (if List.inRange n 3 s then keepIf s r else [n, ..keepIf s r]) :=
  keepIf.eq2 s n r
theorem eq2r ∀ (s n: Nat) (r: List Nat) (h: List.inRange n 3 s = False): keepIf s [n, ..r] = [n, ..keepIf s r] :=
  rewrite keepIf.eq2, h
theorem andNames ∀ (s: Nat) (xs: List Nat): (keepAnd s xs).length ≤ xs.length := match induct (keepAnd s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => (let k: n ≤ 5 := h.right; arithmetic)
  | eq2IfFalse n rest h ih => (let k: (n ∈ 3 ..< s && n <= 5) = False := h; arithmetic)
theorem andHyp ∀ (s: Nat) (xs: List Nat): (keepAnd s xs).length ≤ xs.length := match induct (keepAnd s xs) with
  | eq1 => byComputing
  | eq2IfTrue n rest h ih => (let k: n ∈ 3 ..< s := h.left; arithmetic)
  | eq2IfFalse n rest h ih => arithmetic
theorem growUp ∀ (s f n: Nat): n ≤ grow s f n := match induct (grow s f n) with
  | eq1 n => arithmetic
  | eq2IfTrue f n h ih => arithmetic
  | eq2IfFalse f n h => arithmetic
theorem growStop ∀ (s f n: Nat) (lim: n ∉ 3 ..< s): grow s f n = n := match f with
  | 0 => byComputing
  | Succ k => cases
theorem growStopR ∀ (s f n: Nat) (lim: List.inRange n 3 s = False): grow s f n = n := match f with
  | 0 => byComputing
  | Succ k => rewrite lim
