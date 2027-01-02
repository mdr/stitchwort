-- From text to tokens to a program.
--
--   program    = statement*
--   statement  = NAME "=" expression | "print" expression
--              | "if" expression block ("else" block)? | "while" expression block
--   block      = "{" statement* "}"
--   expression = operand with the operators of `levels` between, loosest first
--   operand    = "not"? atom
--   atom       = NUMBER | "-" NUMBER | "true" | "false" | NAME | "(" expression ")"
namespace Tiny
import Std (Char, Fail, List, NonEmptyList, Option, Parse, Text)
import Std.Parse (Located)
import Std.Parse.Associativity (LeftAssociative)

-- `Key` is a reserved word or a symbol.
type Token = | Num (number: Nat) | Name (text: Text) | Key (text: Text)

def reserved: List Text := ["print", "if", "else", "while", "true", "false", "not", "and", "or"]

-- The longer symbols come first: `<=` isn't `<` and `=`.
def symbols: NonEmptyList Text := ["<=", "==", "<", "=", "+", "-", "*", "/", "%", "(", ")", "{", "}"]

def isNameStart (c: Char): Bool := c.isAsciiLetter || c == '_'

def isNamePart (c: Char): Bool := c.isAsciiAlphanumeric || c == '_'

def wordToken (word: Text): Token := if word ∈ reserved then Key word else Name word

def word(): {Parse Char} Token :=
  let first := Parse.satisfy "a name" isNameStart
  let rest := Parse.takeWhile isNamePart
  wordToken (Text.fromList [first, ..rest.toList])

def token(): {Parse Char} Token :=
  Parse.oneOf [() => Num Parse.nat(), word, () => Key (Parse.pickBy symbols (symbol => symbol))]

def isBlank: Char → Bool := matches
  | ' '
  | '\t'
  | '\r'
  | '\n'

def space(): {Parse Char} () :=
  Parse.takeWhile1 "a space" isBlank
  ()

-- From `#` to the end of the line.
def comment(): {Parse Char} () :=
  Parse.char '#'
  Parse.takeWhile (c => c != '\n')
  ()

-- Blanks, line breaks and comments.
def blanks(): {Parse Char} () :=
  Parse.many (() => Parse.oneOf [space, comment])
  ()

def scan(): {Parse Char} List (Located Token) := Parse.lexer blanks token

def isKey (key: Text) (token: Located Token): Option () := if token.value == Key key then Some () else None

def key (text: Text): {Parse (Located Token)} () := Parse.one "'${text}'" (isKey text)

def simpleAtom: Located Token → Option Expr := match some
  | { value = Num n, .. } => Lit (Number n.toInt)
  | { value = Name name, .. } => Var name
  | { value = Key "true", .. } => Lit (Truth True)
  | { value = Key "false", .. } => Lit (Truth False)

def numberOf: Located Token → Option Nat := match some | { value = Num n, .. } => n

def nameOf: Located Token → Option Text := match some | { value = Name name, .. } => name

def binary (table: List (Text, Expr → Expr → Expr)): Parse.Level (Located Token) Expr := {
  associativity = LeftAssociative,
  operator = token =>
    match token.value with
      | Key text => table.find (.fst == text) |> .map .snd
      | _ => None
}

def levels: List (Parse.Level (Located Token) Expr) := [
  binary [("or", OrElse)],
  binary [("and", AndAlso)],
  binary [("<", Bin Below), ("<=", Bin AtMost), ("==", Bin Same)],
  binary [("+", Bin Plus), ("-", Bin Minus)],
  binary [("*", Bin Times), ("/", Bin Over), ("%", Bin Rest)]
]

def negative(): {Parse (Located Token)} Expr :=
  key "-"
  let n := Parse.one "a number" numberOf
  Lit (Number (-n.toInt))

def brackets (whole: () → {Parse (Located Token)} Expr): {Parse (Located Token)} Expr :=
  key "("
  let inner := whole()
  key ")"
  inner

def atom (whole: () → {Parse (Located Token)} Expr): {Parse (Located Token)} Expr :=
  Parse.oneOf [() => Parse.one "an operand" simpleAtom, negative, () => brackets whole]

def negation (whole: () → {Parse (Located Token)} Expr): {Parse (Located Token)} Expr :=
  key "not"
  Not (atom whole)

def operand (whole: () → {Parse (Located Token)} Expr): {Parse (Located Token)} Expr :=
  Parse.oneOf [() => atom whole, () => negation whole]

def expression(): {Parse (Located Token)} Expr :=
  Parse.recursive (whole => Parse.operators "an operator" levels (() => operand whole))

def block (statements: () → {Parse (Located Token)} List Stmt): {Parse (Located Token)} List Stmt :=
  key "{"
  let inner := statements()
  key "}"
  inner

def statement (statements: () → {Parse (Located Token)} List Stmt): {Parse (Located Token)} Stmt := Parse.oneOf [
  () =>
    let name := Parse.one "a statement" nameOf
    key "="
    Assign name expression(),
  () =>
    key "print"
    Print expression(),
  () =>
    key "if"
    let condition := expression()
    let yes := block statements
    let no := Parse.optional (() =>
      key "else"
      block statements)
    If condition yes (no.getOrElse []),
  () =>
    key "while"
    let condition := expression()
    While condition (block statements)
]

def program(): {Parse (Located Token)} List Stmt :=
  Parse.recursive (statements => Parse.many (() => statement statements))

def Program.parse (source: Text): {Fail} Program := Parse.tokens source scan program

def Expr.parse (source: Text): {Fail} Expr := Parse.tokens source scan expression
