-- expect-error: E-UNKNOWN-NAME
-- A name that no name here is a misspelling of, but that says the same in
-- other words: `Text` for `String`, what a function takes, or some of its words.
import Std (Bool, Date, DecEq, Fail, Int, Json, Nat, Option, Result, Text)

def text (json: Json): Option Text := match json with
  | JString text => Some text
  | _ => None

def words (text: String): Nat := 1

def shown (n: Int): Text := Int.toString n

def day (text: Text): Option Date := Date.ofText text

def before (n: Nat): Nat := match n with
  | 0 => 0
  | S m => m

theorem same ∀ (x y: Nat) (equal: (x == y) = True): x = y := DecEq.eqSound equal

def got (result: Result Nat Text): {Fail} Nat := Result.orFailWith result "no number"
