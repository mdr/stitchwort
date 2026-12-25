-- The library's laws about an `if` on a `Bool`, used on an `if` on a membership.
import Std (Add, Bool, Eq, Exists, Iff, List, Nat, Option, Set)
theorem fm ∀ (xs: List Nat) (s: Set Nat):
    xs.filterMap (x => if x ∈ s then Some (x + 1) else None) = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  List.filterMapIf xs (x => x ∈ s) (x => x + 1)
theorem fmR ∀ (xs: List Nat) (s: Set Nat):
    xs.filterMap (x => if x ∈ s then Some (x + 1) else None) = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  rewrite List.filterMapIf xs (x => x ∈ s) (x => x + 1)
theorem fmRu ∀ (xs: List Nat) (s: Set Nat):
    xs.filterMap (x => if x ∈ s then Some (x + 1) else None) = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  rewrite List.filterMapIf
theorem fmU ∀ (xs: List Nat) (s: Set Nat):
    xs.filterMap (x => if x ∈ s then Some (x + 1) else None) = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  List.filterMapIf _ _ _
theorem fmL ∀ (xs s: List Nat):
    xs.filterMap (x => if x ∈ s then Some (x + 1) else None) = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  List.filterMapIf xs (x => x ∈ s) (x => x + 1)
theorem fmLR ∀ (xs s: List Nat):
    xs.filterMap (x => if x ∈ s then Some (x + 1) else None) = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  rewrite List.filterMapIf xs (x => x ∈ s) (x => x + 1)
theorem fmLR2 ∀ (xs s: List Nat):
    xs.filterMap (x => if x ∈ s then Some (x + 1) else None) = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  rewrite List.filterMapIf
theorem fl ∀ (xs: List Nat) (s: Set Nat):
    (xs.flatMap (x => if x ∈ s then [x, x] else [])) = (xs.filter (x => x ∈ s)).flatMap (x => [x, x]) :=
  rewrite List.flatMapIf
theorem flU ∀ (xs: List Nat) (s: Set Nat):
    (xs.flatMap (x => if x ∈ s then [x, x] else [])) = (xs.filter (x => x ∈ s)).flatMap (x => [x, x]) :=
  List.flatMapIf _ _ _
theorem sf ∀ (xs: List Nat) (s: Set Nat):
    (xs.filter (x => x ∈ s)).sumBy (x => x) = xs.sumBy (x => if x ∈ s then x else 0) :=
  List.sumByFilter xs (x => x) (x => x ∈ s)
theorem sfR ∀ (xs: List Nat) (s: Set Nat):
    (xs.filter (x => x ∈ s)).sumBy (x => x) = xs.sumBy (x => if x ∈ s then x else 0) :=
  rewrite List.sumByFilter
theorem sfB ∀ (xs: List Nat) (s: Set Nat):
    (xs.filter (x => x ∈ s)).sumBy (x => x) = xs.sumBy (x => if x ∈ s then x else 0) :=
  rewrite <- List.sumByFilter xs (x => x) (x => x ∈ s)
theorem ms ∀ (xs: List Nat) (s: Set Nat):
    (xs.map (x => if x ∈ s then x + 0 else x)).sumBy (x => x) = xs.sumBy (x => x) :=
  List.sumByMapIfSame xs (x => x ∈ s) (x => x + 0) (x => x) (x m => byComputing)
theorem msR ∀ (xs: List Nat) (s: Set Nat):
    (xs.map (x => if x ∈ s then x + 0 else x)).sumBy (x => x) = xs.sumBy (x => x) :=
  rewrite List.sumByMapIfSame xs (x => x ∈ s) (x => x + 0) (x => x) (x m => byComputing)
theorem tf ∀ (n: Nat) (s: Set Nat): (if n ∈ s then True else False) = s.contains n := Bool.ifTrueElseFalse _
theorem tfR ∀ (n: Nat) (s: Set Nat): (if n ∈ s then True else False) = s.contains n := rewrite Bool.ifTrueElseFalse
theorem tfRs ∀ (n: Nat) (s: Set Nat): (if n ∈ s then True else False) = s.contains n :=
  rewrite Bool.ifTrueElseFalse (s.contains n)
theorem ft ∀ (n: Nat) (s: List Nat): (if n ∈ s then False else True) = !(s.contains n) := Bool.ifFalseElseTrue _
theorem ftR ∀ (n: Nat) (s: List Nat): (if n ∈ s then False else True) = !(s.contains n) := rewrite Bool.ifFalseElseTrue
theorem single ∀ (n: Nat) (s: Set Nat): (if n ∈ s then [n] else []).length = if n ∈ s then 1 else 0 :=
  List.lengthIfSingleton _ _
theorem singleR ∀ (n: Nat) (s: Set Nat): (if n ∈ s then [n] else []).length = if n ∈ s then 1 else 0 :=
  rewrite List.lengthIfSingleton
theorem mem ∀ (n m: Nat) (s: Set Nat) (h: m ∈ (if n ∈ s then [n] else [])): m = n :=
  ((List.memIfSingleton _ _ _).forward h).right
theorem memS ∀ (n m: Nat) (s: Set Nat) (h: m ∈ (if n ∈ s then [n] else [])): m = n :=
  ((List.memIfSingleton (s.contains n) n m).forward h).right
theorem memF ∀ (xs: List Nat) (s: Set Nat) (y: Nat)
    (h: y ∈ xs.filterMap (x => if x ∈ s then Some x else None)):
    ∃ (x ∈ xs) => (s.contains x = True) ∧ (y = x) :=
  (List.memFilterMapIf xs (x => x ∈ s) (x => x) y).forward h
theorem memFu ∀ (xs: List Nat) (s: Set Nat) (y: Nat)
    (h: y ∈ xs.filterMap (x => if x ∈ s then Some x else None)):
    ∃ (x ∈ xs) => (s.contains x = True) ∧ (y = x) :=
  (List.memFilterMapIf _ _ _ _).forward h
theorem compr ∀ (xs: List Nat) (s: Set Nat):
    [for x in xs, if x ∈ s => x + 1] = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  List.filterMapIf _ _ _
theorem comprR ∀ (xs: List Nat) (s: Set Nat):
    [for x in xs, if x ∈ s => x + 1] = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  rewrite List.filterMapIf
theorem comprLR ∀ (xs s: List Nat): [for x in xs, if x ∈ s => x + 1] = (xs.filter (x => x ∈ s)).map (x => x + 1) :=
  rewrite List.filterMapIf
theorem comprMem ∀ (xs: List Nat) (s: Set Nat) (y: Nat) (h: y ∈ [for x in xs, if x ∈ s => x]): y ∈ s :=
  match (List.memFilterMapIf _ _ _ _).forward h with | Witness x (Both _ (Both there same)) => (rewrite same then there)
