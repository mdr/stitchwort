-- Collections with odd keys, one behind a type parameter, and ones a person makes.
import Std (Bag, BiMap, Bool, Char, Eq, Fin, Int, List, Map, Nat, NonEmptyList, Option, Ord, Pair, Set, Text)
type Suit = | Hearts | Spades
type Card = { suit: Suit, rank: Nat }
type Deck = { cards: List Card, trumps: Set Suit }
def Deck.contains (d: Deck) (c: Card): Bool := c ∈ d.cards && c.suit ∉ d.trumps
def viaField (d: Deck) (c: Card): Nat := if c ∈ d.cards || c.suit ∈ d.trumps then 1 else 2
def viaPair (m: Map (Pair Int Int) Char) (p: Pair Int Int): Nat := if (p.fst + 1, p.snd) ∈ m then 1 else 2
def viaList (m: Map (List Nat) Char) (p: List Nat): Nat := if [1, ..p] ∈ m && p ∉ m then 1 else 2
def viaCard (m: Map Card Char) (p: Card): Nat := if { p | rank = 3 } ∈ m then 1 else 2
def viaOpt (m: Set (Option Nat)): Nat := if Some 3 ∈ m || None ∈ m then 1 else 2
def viaText (m: BiMap Text Nat) (t: Text): Nat := if t ++ "x" ∉ m then 1 else 2
def viaBag (m: Bag Char) (t: Char): Nat := if t ∈ m && m.count t > 1 then 1 else 2
def poly [k: Type] [auto o: Ord k] (s: Set k) (x: k): Nat := if x ∈ s then 1 else 2
def polyM [k v: Type] [auto o: Ord k] (s: Map k v) (x: k): Bool := x ∉ s || x ∈ s
def polyL [k: Type] [auto o: DecEq k] (s: List k) (x: k): Bool := x ∉ s || x ∈ s
theorem polyTwo ∀ [k: Type] [auto o: Ord k] (s: Set k) (x: k): poly s x ≤ 2 := cases
theorem polyIn ∀ [k: Type] [auto o: Ord k] (s: Set k) (x: k) (h: x ∈ s): poly s x = 1 := cases
def fin (s: List (Fin 5)) (x: Fin 5): Nat := if x ∈ s then 1 else 2
def finLit (s: Set (Fin 5)): Nat := if 3 ∈ s then 1 else 2
def intLit (s: Set Int): Nat := if -3 ∈ s && 4 ∉ s then 1 else 2
def intList (x: Int): Nat := if x ∈ [-1, 0, 1] then 1 else 2
def charIn (c: Char): Nat := if c ∈ ['a', 'e'] || c ∈ "xyz".toList then 1 else 2
def dig (c: Char): Bool := c ∈ ['0', '1'] && c != '0'
def pairLet (xs: List (Pair Nat Nat)) (s: Set Nat): List Nat := xs.map ((a, b) => if a ∈ s && b ∉ s then a else b)
def filterMapped (xs: List Nat) (s: Set Nat): List Nat := xs.filterMap (match some | x if x ∈ s => x)
def items (n: Nat) (s: Set Nat): List Nat := [1, if n ∈ s => n, if n ∉ s => ..[n, n]]
def fold (xs: List Nat) (s: Set Nat): Nat := xs.foldLeft 0 (acc x => if x ∈ s then acc + x else acc)
def twice (n: Nat) (s: Set Nat): Nat := (if n ∈ s then 1 else 0) + (if n ∈ s then 1 else 0)
def lets (n: Nat) (xs: List Nat): Nat :=
  let s := xs.toSet
  let big := s.size
  if n ∈ s && big > 3 then
    let t := s.insert n
    if n + 1 ∈ t then 1 else 2
  else 3
theorem twiceA ∀ (n: Nat) (s: Set Nat): twice n s = 2 * (if n ∈ s then 1 else 0) := cases
theorem foldT ∀ (s: Set Nat): fold [] s = 0 := byComputing
theorem run1: fold [1, 2, 3, 4] [2, 4].toSet = 6 := byComputing
theorem run2: items 3 [3].toSet = [1, 3] := byComputing
theorem run3: filterMapped [1, 2, 3] [2, 3].toSet = [2, 3] := byComputing
theorem run4: viaBag ['a', 'a'].toBag 'a' = 1 := byComputing
