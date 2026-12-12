-- `length-in-loop` stays quiet on a count carried down, a length taken once
-- outside the loop or in a base case, a length of a parameter the recursion
-- leaves alone, and a user's own `length`.
import Std (List, Nat, Text)

def numberFast (items: List Nat) (next: Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => numberFast rest (next + 1) ["${next}. ${item}", ..done]

def numberFrom (items: List Nat): List Text := numberFast items (items.length + 1) []

def baseCase (items done: List Nat): Nat := match items with
  | [] => done.length
  | [item, ..rest] => baseCase rest [item, ..done]

@[allow "fold"]
def fixedBound (items limit: List Nat): List Nat := match items with
  | [] => []
  | [item, ..rest] => [item + limit.length, ..fixedBound rest limit]

def Own.length (xs: List Nat): Nat := 0

@[allow "fold"]
def ownLength (items done: List Nat): List Nat := match items with
  | [] => done
  | [item, ..rest] => ownLength rest [item + Own.length done, ..done]

def foldOuter (items: List Nat): List Nat := items.foldLeft [] (acc item => [item + items.length, ..acc])

@[allow "fold"]
@[allow "length-in-loop"]
def allowed (items done: List Nat): List Nat := match items with
  | [] => done
  | [item, ..rest] => allowed rest [item + done.length, ..done]
