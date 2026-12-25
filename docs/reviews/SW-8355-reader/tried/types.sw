-- A membership in a type, in a dependent branch, with a function's result, in instances and defaults.
import Std (Bag, BiMap, Bool, Eq, List, Map, Nat, NonEmptyList, Option, Pair, Set, Text)
def T (n: Nat) (s: Set Nat): Type := if n ∈ s then Nat else Text
def TL (n: Nat) (s: List Nat): Type := if n ∈ s then Nat else Text
def TR (n: Nat): Type := if n ∈ 3 ..< 9 then Nat else Text
def TT (n: Nat): Type := if n ∈ 3 ..< 9 && n != 4 then Nat else Text
def P (n: Nat) (s: Set Nat): Prop := if n ∈ s then n = 1 else n = 2
def PL (n: Nat) (s: List Nat): Prop := if n ∈ s then n = 1 else n = 2
def inT: TR 4 := 5
def outT: TR 1 := "x"
def inTL: TL 4 [4] := 5
def inTS: T 4 [4].toSet := 5
def mk (n: Nat) (s: Set Nat) (a b: T n s): T n s := if n ∈ s then a else b
def fill (n: Nat): TR n := match e: List.inRange n 3 9 with
  | True => (0: Nat)
  | False => "x"
def fillI (n: Nat): TR n :=
  if n ∈ 3 ..< 9 then (rewrite (byFacts: List.inRange n 3 9 = True) then 0)
  else (rewrite (byFacts: List.inRange n 3 9 = False) then "x")
theorem pp ∀ (n: Nat) (s: Set Nat) (h: s.contains n) (k: n = 1): P n s := rewrite h then k
theorem ppc ∀ (n: Nat) (s: Set Nat) (h: n ∈ s) (k: P n s): n = 1 := cases
theorem ppcL ∀ (n: Nat) (s: List Nat) (h: s.contains n) (k: PL n s): n = 1 := cases
def fun (n: Nat) (s: Set Nat): Nat → Nat := if n ∈ s then (x => x + 1) else (x => x)
def funA (n: Nat) (s: Set Nat) (x: Nat): Nat := (if n ∈ s then (y => y + 1) else (y => y)) x
def funB (n: Nat) (s: List Nat) (x: Nat): Nat := (if n ∈ s then Nat.add 1 else Nat.mul 2) x
def pairOf (n: Nat) (s: Set Nat): Pair Nat Text := if n ∈ s then (n, "a") else (0, "b")
def letBool (n: Nat) (s: Set Nat): Nat :=
  let there := n ∈ s
  if there then 1 else 2
def letBoolT (n: Nat) (s: Set Nat): Nat :=
  let there: Bool := n ∈ s
  if there then 1 else 2
def eqTrue (n: Nat) (s: Set Nat): Nat := if (n ∈ s) == True then 1 else 2
def eqEach (n m: Nat) (s: Set Nat): Nat := if (n ∈ s) == (m ∈ s) then 1 else 2
def generic [a: Type] [auto e: DecEq a] (x: a) (xs: List a): Nat := if x ∈ xs then 1 else 2
def genericN [a: Type] [auto e: DecEq a] (x: a) (xs: NonEmptyList a): Nat := if x ∈ xs then 1 else 2
def generic2 (x: a) (xs: List a) [auto e: DecEq a]: Bool := x ∉ xs && xs.length < 5
def optional (x: Nat) (o: Option (Set Nat)): Nat := match o with
  | Some s if x ∈ s => 1
  | Some _ => 2
  | None => 3
def ofLambda (xss: List (Set Nat)): List Nat := xss.map (s => if 1 ∈ s then 1 else 2)
def ofLambdaL (xss: List (List Nat)): List Nat := xss.map (s => if 1 ∈ s && 2 ∉ s then 1 else 2)
def later (xs: List Nat): Nat :=
  let check := s => if 3 ∈ s then 1 else 2
  check xs
def laterS (xs: Set Nat): Nat :=
  let check := s => if 3 ∈ s then 1 else 2
  check xs
def laterR (xs: Set Nat): Bool :=
  let check := s => 3 ∈ s && 4 ∉ s
  check xs
def lit (n: Nat): Nat := if n ∈ [1, 2, 3] then 1 else 2
def litS (n: Nat): Nat := if n ∈ [1, 2, 3].toSet then 1 else 2
def litE (n: Nat): Nat := if n ∈ [] then 1 else 2
def litT (t: Text): Nat := if t ∈ ["a", "b"] then 1 else 2
def litP (n m: Nat): Nat := if (n, m) ∈ [(1, 2), (3, 4)] then 1 else 2
def ifc (n: Nat) (b: Bool) (s t: Set Nat): Nat := if n ∈ (if b then s else t) then 1 else 2
def unio (n: Nat) (s t: Set Nat): Nat := if n ∈ s ∪ t then 1 else 2
def plus (n: Nat) (s t: List Nat): Nat := if n + 1 ∈ s ++ t then 1 else 2
def nots (n: Nat) (s: Set Nat): Nat := if !(!(n ∈ s)) then 1 else 2
def nots2 (n: Nat) (s: Set Nat): Nat := if not (n ∉ s) then 1 else 2
def imp (n: Nat) (s: Set Nat): Nat := if (n ∈ s) != True then 1 else 2
def mapv (n: Nat) (m: Map Nat (List Nat)): Nat := if n ∈ m.getOr [] n then 1 else 2
def deflt (n: Nat) (s: Set Nat): Nat := (if n ∈ s then Some n else None).getOr 0
def matchIf (n: Nat) (s: Set Nat): Nat := match (if n ∈ s then Some n else None) with
  | Some k => k
  | None => 0
theorem runsA: funA 1 [1].toSet 4 = 5 := byComputing
theorem runsB: generic 'a' ['a'] = 1 := byComputing
