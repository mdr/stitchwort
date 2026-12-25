import Std (Bag, Bool, Eq, List, Map, Nat, NonEmptyList, Set, Text)
def pick (s: Set Nat): Nat → Nat
  | n if n ∈ s => n
  | _ => 0
def pickN (s: Set Nat): Nat → Nat
  | n if n ∉ s => n
  | _ => 0
def pickA (s: Set Nat): Nat → Nat
  | n if n ∈ s && n <= 5 => n
  | _ => 0
def keep (s: Set Nat): List Nat → List Nat
  | [] => []
  | [n, ..rest] if n ∈ s => keep s rest
  | [n, ..rest] => [n, ..keep s rest]
def keepIf (s: Set Nat): List Nat → List Nat
  | [] => []
  | [n, ..rest] => if n ∈ s then keepIf s rest else [n, ..keepIf s rest]
def grow (fuel n: Nat) (s: Set Nat): Nat := match fuel with
  | 0 => n
  | Succ f => if n ∈ s then grow f (n + 1) s else n
theorem eq1T ∀ (s: Set Nat) (n: Nat) (h: s.contains n = True): pick s n = n := pick.eq1 s n h
theorem eq1M ∀ (s: Set Nat) (n: Nat) (h: n ∈ s): pick s n = n := pick.eq1 s n h
theorem eq2F ∀ (s: Set Nat) (n: Nat) (h: s.contains n = False): pick s n = 0 := pick.eq2 s n h
theorem eq2M ∀ (s: Set Nat) (n: Nat) (h: n ∉ s): pick s n = 0 := pick.eq2 s n h
theorem eq2R ∀ (s: Set Nat) (n: Nat) (h: s.contains n = False): pick s n = 0 := rewrite pick.eq2 s n h
theorem eq2Fb ∀ (s: Set Nat) (n: Nat) (h: (n ∈ s) = False): pick s n = 0 := pick.eq2 s n h
theorem eq2by ∀ (s: Set Nat) (n: Nat) (h: s.contains n = False): pick s n = 0 := pick.eq2 s n (byFacts)
theorem eq2byR ∀ (s: Set Nat) (n: Nat) (h: s.contains n = False): pick s n = 0 := rewrite pick.eq2 [byFacts]
theorem eqN1F ∀ (s: Set Nat) (n: Nat) (h: (!s.contains n) = True): pickN s n = n := pickN.eq1 s n h
theorem eqN1M ∀ (s: Set Nat) (n: Nat) (h: n ∉ s): pickN s n = n := pickN.eq1 s n h
theorem eqN2F ∀ (s: Set Nat) (n: Nat) (h: (!s.contains n) = False): pickN s n = 0 := pickN.eq2 s n h
theorem eqN2M ∀ (s: Set Nat) (n: Nat) (h: n ∈ s): pickN s n = 0 := pickN.eq2 s n h
theorem eqA1 ∀ (s: Set Nat) (n: Nat) (h: (n ∈ s && n <= 5) = True): pickA s n = n := pickA.eq1 s n h
theorem eqA1p ∀ (s: Set Nat) (n: Nat) (h: n ∈ s ∧ n ≤ 5): pickA s n = n := pickA.eq1 s n h
theorem eqA1b ∀ (s: Set Nat) (n: Nat) (h: (s.contains n && n <= 5) = True): pickA s n = n := pickA.eq1 s n h
theorem eqA2 ∀ (s: Set Nat) (n: Nat) (h: (n ∈ s && n <= 5) = False): pickA s n = 0 := pickA.eq2 s n h
theorem eqA2b ∀ (s: Set Nat) (n: Nat) (h: (s.contains n && n <= 5) = False): pickA s n = 0 := pickA.eq2 s n h
theorem keep2 ∀ (s: Set Nat) (n: Nat) (r: List Nat) (h: s.contains n = True): keep s [n, ..r] = keep s r :=
  keep.eq2 s n r h
theorem keep3 ∀ (s: Set Nat) (n: Nat) (r: List Nat) (h: s.contains n = False): keep s [n, ..r] = [n, ..keep s r] :=
  keep.eq3 s n r h
theorem keepIf2 ∀ (s: Set Nat) (n: Nat) (r: List Nat) (h: s.contains n = True): keepIf s [n, ..r] = keepIf s r :=
  rewrite h
theorem keepIf3 ∀ (s: Set Nat) (n: Nat) (r: List Nat)
    (h: s.contains n = False):
    keepIf s [n, ..r] = [n, ..keepIf s r] :=
  rewrite keepIf, h
theorem indL ∀ (s: Set Nat) (xs: List Nat): (keep s xs).length ≤ xs.length := match induct (keep s xs) with
  | eq1 => byComputing
  | eq2 n rest h ih => arithmetic
  | eq3 n rest h ih => arithmetic
theorem indUse ∀ (s: Set Nat) (xs: List Nat) (x: Nat) (m: x ∈ keep s xs): x ∈ xs := match induct (keep s xs) with
  | eq1 => m
  | eq2 n rest h ih => Inr (ih m)
  | eq3 n rest h ih =>
    match m with
      | Inl same => Inl same
      | Inr later => Inr (ih later)
theorem indHyp ∀ (s: Set Nat) (xs: List Nat) (x: Nat)
    (no: ∀ (n: Nat) => s.contains n = False → 1 = 2 → 1 = 2):
    (keep s xs).length ≤ xs.length :=
  match induct (keep s xs) with
    | eq1 => byComputing
    | eq2 n rest h ih =>
      let k: s.contains n = True := h
      arithmetic
    | eq3 n rest h ih =>
      let k: s.contains n = False := h
      arithmetic
theorem indHypM ∀ (s: Set Nat) (xs: List Nat): (keep s xs).length ≤ xs.length := match induct (keep s xs) with
  | eq1 => byComputing
  | eq2 n rest h ih =>
    let k: n ∈ s := h
    arithmetic
  | eq3 n rest h ih =>
    let k: n ∉ s := h
    arithmetic
theorem indIf ∀ (s: Set Nat) (xs: List Nat): (keepIf s xs).length ≤ xs.length := match induct (keepIf s xs) with
  | eq1 => byComputing
  | eq2 n rest ih => cases then arithmetic
theorem indCall ∀ (s: Set Nat) (xs: List Nat): (keep s xs).length ≤ xs.length :=
  keep.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest h ih => arithmetic)
    (n rest h ih => arithmetic)
    xs
theorem indCallH ∀ (s: Set Nat) (xs: List Nat): (keep s xs).length ≤ xs.length :=
  keep.induct s
    (xs result => result.length ≤ xs.length)
    byComputing
    (n rest (h: s.contains n = True) ih => arithmetic)
    (n rest (h: s.contains n = False) ih => arithmetic)
    xs
theorem indGrow ∀ (f n: Nat) (s: Set Nat): n ≤ grow f n s := match induct (grow f n s) with
  | eq1 n => byComputing
  | eq2 f n ih => cases then arithmetic
theorem recGrow ∀ (f n: Nat) (s: Set Nat): n ≤ grow f n s := match f with
  | 0 => byComputing
  | Succ g =>
    let ih := recGrow g (n + 1) s
    cases then arithmetic
theorem recGrowIf ∀ (f n: Nat) (s: Set Nat): n ≤ grow f n s := match f with
  | 0 => byComputing
  | Succ g => if n ∈ s then (let ih := recGrowIf g (n + 1) s; arithmetic) else arithmetic
theorem recGrowM ∀ (f n: Nat) (s: Set Nat): n ≤ grow f n s := match f with
  | 0 => byComputing
  | Succ g =>
    match e: s.contains n with
      | True => (rewrite e then arithmetic [recGrowM g (n + 1) s])
      | False => rewrite e then byComputing
theorem guardCases ∀ (s: Set Nat) (n: Nat): pick s n ≤ n := cases
theorem guardMatch ∀ (s: Set Nat) (n: Nat): pick s n ≤ n := match n with
  | k if s.contains n => cases
  | _ => cases
