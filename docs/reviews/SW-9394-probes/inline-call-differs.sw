-- The same parser with its second call named by a `let` and written inline.
import Std (Char, Int, List, Nat, Option, Parse)

type Value = | Number (number: Int)
type Expr = | Lit (value: Value)

def item (): {Parse Char} Nat := Parse.one "an item" (x => if x == '0' then Some 0 else None)

def named (): {Parse Char} Expr :=
  let n := item()
  Lit (Number (-n.toInt))

def inline (): {Parse Char} Expr := Lit (Number (-item().toInt))

def inlineFlat (): {Parse Char} Int := -item().toInt
def namedFlat (): {Parse Char} Int :=
  let n := item()
  -n.toInt

theorem sameFlat ∀ (rest: List Char) (h: Parse.Declines namedFlat rest): Parse.Declines inlineFlat rest := h

theorem same ∀ (rest: List Char) (h: Parse.Declines named rest): Parse.Declines inline rest := h

theorem sameRun ∀ (rest: List Char): Parse.run rest inline = Parse.run rest named := byComputing
