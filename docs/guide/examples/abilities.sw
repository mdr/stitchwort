-- Chapter 8: abilities and handlers.
import Std (Abort, Char, Each, Fail, IO, List, Map, Nat, Option, Parse, Random, Result, State, Text, Throw)
import Std.Effect (Always, Effects)
import Std.Fail (fail, need, ensure, toResult)
import Std.Parse (char, nat)

-- begin declare
ability Log where
  say: Text → {Log} ()

def checkout (items: Nat): {Log} Nat :=
  say "checking out ${items} items"
  let price := items * 5
  say "the price is ${price}"
  price
-- end declare

-- begin handle
def collectLog (prog: () → {Log | e} a): {e} (a, List Text) :=
  let run: List Text → {e} (a, List Text) :=
    handle prog() with
      | return result => said => (result, said.reverse)
      | say message, resume => said => resume () [message, ..said]
  run []

test "collected" := collectLog (() => checkout 3) == (15, ["checking out 3 items", "the price is 15"])
-- end handle

-- begin ignore
def quietly (prog: () → {Log | e} a): {e} a :=
  handle prog() with
    | return result => result
    | say _, resume => resume ()

test "ignored" := quietly (() => checkout 2) == 10
-- end ignore

-- begin print
def printLog (prog: () → {Log, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | say message, resume =>
      IO.print "log: ${message}"
      resume ()

def main(): {IO} () :=
  let price := printLog (() => checkout 4)
  IO.print "total: ${price}"
-- end print

-- begin state
ability Counter where
  next: () → {Counter} Nat

def label (names: List Text): {Counter} List Text := names.map (name => "${next()}. ${name}")

def counting (start: Nat) (prog: () → {Counter | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | next (), resume => count => resume count (count + 1)
  run start

test "numbered" := counting 1 (() => label ["tea", "milk"]) == ["1. tea", "2. milk"]
-- end state

-- begin clause-pattern
ability Courier where
  quote: (Text, Nat) → {Courier} Option Nat

def pretendCourier (prog: () → {Courier | e} a): {e} a :=
  handle prog() with
    | return result => result
    | quote (town, weight), resume => resume (if town == "Rockall" then None else Some (weight * 2))

test "a quote" := pretendCourier (() => quote ("Leeds", 21)) == Some 42
test "no service" := pretendCourier (() => quote ("Rockall", 21)) == None
-- end clause-pattern

-- begin std-state
def labelWithState (names: List Text): {State Nat} List Text :=
  names.map (name => "${State.update (n => (n, n + 1))}. ${name}")

test "numbered with State" := State.eval 1 (() => labelWithState ["tea", "milk"]) == ["1. tea", "2. milk"]
-- end std-state

-- begin std-random
def twoRolls (): {State Nat} (Nat, Nat) := (Random.drawBetween 1 6, Random.drawBetween 1 6)

test "rolls are from 1 to 6" := (Random.eval 42 twoRolls).fst in 1 ..= 6 ∧ (Random.eval 42 twoRolls).snd in 1 ..= 6
test "the same seed replays" := Random.eval 42 twoRolls == Random.eval 42 twoRolls
test "the second draw starts from the first's seed" :=
  let (first, next) := Random.between 42 1 6
  Random.eval 42 twoRolls == (first, (Random.between next 1 6).fst)
-- end std-random

-- begin polymorphic
def applyTwice (f: a → {e} a) (x: a): {e} a := f (f x)

test "pure" := applyTwice (n => n + 1) 0 == 2
def loggedStep (n: Nat): {Log} Nat :=
  say "at ${n}"
  n + 1

test "with an ability" := collectLog (() => applyTwice loggedStep 0) == (2, ["at 0", "at 1"])
-- end polymorphic

-- begin fail
type Turn = { left: Bool, distance: Nat }

def Turn.parse (text: Text): {Fail} Turn :=
  let (direction, rest) := need text.uncons "expected a turn, got nothing"
  ensure (direction == 'L' ∨ direction == 'R') "expected L or R, got '${text}'"
  { left = direction == 'L', distance = rest.toNatOrFail }

def parseTurns (lines: List Text): {Fail} List Turn := lines.map Turn.parse

test "a turn" := toResult (() => Turn.parse "L68") == Ok { left = True, distance = 68 }
test "a bad turn" := toResult (() => parseTurns ["L1", "X2"]) == Err "expected L or R, got 'X2'"
test "an array stops at the bad turn" :=
  toResult (() => ["L1", "X2", "R"].toArray.map Turn.parse) == Err "expected L or R, got 'X2'"
test "a text stops at the bad character" :=
  toResult (() => "12x".all (c => if c == 'x' then fail "bad character" else True)) == Err "bad character"
test "a map stops at the bad value" :=
  toResult (() => (Map.fromList [(1, "L1"), (2, "X2"), (3, "Y3")]).map Turn.parse |> .size)
    == Err "expected L or R, got 'X2'"
test "context" :=
  toResult (() => Fail.context "line 2" (() => Turn.parse "R")) == Err "line 2: expected a whole number, got ''"
-- end fail

-- begin if-line-check
def Row.at (tiles: List Char) (column: Nat): {Fail} Char :=
  if column >= tiles.length then fail "column ${column} is off the row"
  tiles.getLt column

test "in the row" := toResult (() => Row.at ['a', 'b'] 1) == Ok 'b'
test "off the row" := toResult (() => Row.at ['a', 'b'] 2) == Err "column 2 is off the row"
-- end if-line-check

-- begin let-else-fail
def priceOf (prices: Map Text Nat) (item: Text): {Fail} Nat :=
  let Some price := prices.get item else fail "no price for ${item}"
  price * 2

def firstMove (lines: List Text): {Fail} Text :=
  let [first, .._] := lines else fail "no moves"
  first.trim

test "a price" := toResult (() => priceOf (Map.fromList [("tea", 3)]) "tea") == Ok 6
test "no price" := toResult (() => priceOf (Map.fromList [("tea", 3)]) "cake") == Err "no price for cake"
test "no moves" := toResult (() => firstMove []) == Err "no moves"
-- end let-else-fail

-- begin let-spec
def withHead (xs: List Nat) (first: Nat) [auto isHead: xs.head = Some first]: Nat := first * 10

def headTimesTen (xs: List Nat): {Fail} Nat :=
  let first := xs.head |> .orFail "no items"
  withHead xs first

--| The last item of `xs`, or fail.
def lastItem (xs: List Nat): {Fail} Nat := xs.last.orFail "no items"

theorem lastItemSpec ∀ (xs: List Nat): Always (x => xs.last = Some x) (lastItem xs) :=
  Option.orFailSpec xs.last "no items"

test "head" := toResult (() => headTimesTen [4, 5]) == Ok 40
-- end let-spec

-- begin abort
def halfOf (n: Nat): {Abort} Nat :=
  Abort.ensure (n % 2 == 0)
  n / 2

test "abort" := Abort.toOption (() => halfOf 6) == Some 3 ∧ Abort.toOption (() => halfOf 7) == None
-- end abort

-- begin throw
type OrderError = | OutOfStock (item: Text) | TooMany (asked: Nat)

def reserve (stock: Map Text Nat) (item: Text) (asked: Nat): {Throw OrderError} Nat :=
  Throw.ensure (asked ≤ 10) (TooMany asked)
  let onHand := (stock.get item).orThrow (OutOfStock item)
  if onHand < asked then Throw.throw (OutOfStock item)
  onHand - asked

def OrderError.status: OrderError → Nat
  | OutOfStock _ => 409
  | TooMany _ => 422

def tea: Map Text Nat := Map.fromList [("tea", 3)]

test "reserved" := Throw.toResult (() => reserve tea "tea" 2) == Ok 1
test "refused, and how" := Throw.toResult (() => reserve tea "cake" 1) == Err (OutOfStock "cake")
test "each refusal has its status" :=
  [1, 4, 50].map (asked => Throw.recover (.status) (() => (reserve tea "tea" asked; 200))) == [200, 409, 422]
test "as a failure, with a message" :=
  toResult (() => Throw.orFail (error => "status ${error.status}") (() => reserve tea "tea" 50)) == Err "status 422"
-- end throw

-- begin let-arrow-fail
def theOnly (xs: List a) (message: Text): {Fail} Option a := match xs with
  | [] => None
  | [x] => Some x
  | _ => fail message

def tallest (heights: List (Text, Nat)): {Fail} Option Text :=
  let top <- heights.map .snd |> .maximum
  let name <- heights.filter (.snd == top) |> .map .fst |> theOnly "a tie at ${top}"
  Some name

test "one tallest" := toResult (() => tallest [("ash", 20), ("oak", 25)]) == Ok (Some "oak")
test "none" := toResult (() => tallest []) == Ok None
test "a tie fails" := toResult (() => tallest [("ash", 25), ("oak", 25)]) == Err "a tie at 25"
-- end let-arrow-fail

-- begin each
def triples (n: Nat): List (Nat, Nat, Nat) := Each.collect (() =>
  let a := Each.each (1 ..= n)
  let b := Each.each (a ..= n)
  let c := Each.each (b ..= n)
  Each.require (a * a + b * b == c * c)
  (a, b, c))

test "pythagorean triples" := triples 13 == [(3, 4, 5), (5, 12, 13), (6, 8, 10)]
-- end each

-- begin parse
type Box = { x: Nat, y: Nat, z: Nat }

def box(): {Parse Char} Box :=
  let x := nat()
  char ','
  let y := nat()
  char ','
  let z := nat()
  { x, y, z }

def parseBoxes (input: Text): {Fail} List Box := Parse.eachLine input box

test "boxes" :=
  toResult (() => parseBoxes "162,817,812\n57,618,57\n")
    == Ok [{ x = 162, y = 817, z = 812 }, { x = 57, y = 618, z = 57 }]
test "a bad box" :=
  toResult (() => parseBoxes "162,817,812\n57,6x8,57\n") == Err "line 2, column 5: expected ',', got 'x'"
-- end parse

-- begin lex-parse
type Token =
  | Num (value: Nat)
  | Name (text: Text)
  | Plus
  | Times
  | Open
  | Close

type Expr =
  | Lit (value: Nat)
  | Var (name: Text)
  | Add (left: Expr) (right: Expr)
  | Mul (left: Expr) (right: Expr)

def token(): {Parse Char} Token := Parse.oneOf [
  () => Num nat(),
  () => Name (Parse.takeWhile1 "a name" Char.isAsciiLetter),
  () =>
    char '+'
    Plus,
  () =>
    char '*'
    Times,
  () =>
    char '('
    Open,
  () =>
    char ')'
    Close
]

def operandOf (token: Parse.Located Token): Option Expr :=
  token
    |> match some
      | { value = Num value, .. } => Lit value
      | { value = Name name, .. } => Var name

def symbolIs (wanted: Token) (token: Parse.Located Token): Option () := if token.value == wanted then Some () else None

def symbol (what: Text) (wanted: Token): {Parse (Parse.Located Token)} () := Parse.one what (symbolIs wanted)

def expression(): {Parse (Parse.Located Token)} Expr := Parse.recursive (self =>
  let atom := () =>
    Parse.oneOf [
      () => Parse.one "an operand" operandOf,
      () =>
        symbol "'('" Open
        let inner := self()
        symbol "')'" Close
        inner
    ]
  let product := () =>
    Parse.chainLeft atom (() =>
      symbol "'*'" Times
      (left right => Mul left right))
  Parse.chainLeft product (() =>
    symbol "'+'" Plus
    (left right => Add left right)))

def parseExpression (input: Text): {Fail} Expr := Parse.tokens input (() => Parse.lexer Parse.spaces token) expression

test "lex, then parse" :=
  toResult (() => parseExpression "1 + 2 * (x + 3)") == Ok (Add (Lit 1) (Mul (Lit 2) (Add (Var "x") (Lit 3))))
test "spaces around the tokens" := toResult (() => parseExpression " 1 + 2 ") == Ok (Add (Lit 1) (Lit 2))
test "a bad token" :=
  toResult (() => parseExpression "1 + * 2") == Err "line 1, column 5: expected an operand or '(', got '*'"
test "the end of the input" :=
  toResult (() => parseExpression "(1 + 2")
    == Err "line 1, column 7: expected '*', '+' or ')', got the end of the input"
test "a character no token starts with" :=
  toResult (() => parseExpression "1 + ?")
    == Err "line 1, column 5: expected a number, a name, '+', '*', '(', ')' or the end of the line, got '?'"
-- end lex-parse

-- begin effects-parameter
type Hooks (e: Effects) = { before: Nat → {e} (), after: Nat → {e} () }

def withHooks (hooks: Hooks e) (step: Nat → Nat) (n: Nat): {e} Nat :=
  hooks.before n
  let result := step n
  hooks.after result
  result

def doubled (n: Nat): {Log} Nat :=
  withHooks { before = m => say "before ${m}", after = m => say "after ${m}" } (m => m * 2) n

test "hooks" := collectLog (() => doubled 5) == (10, ["before 5", "after 10"])
-- end effects-parameter
