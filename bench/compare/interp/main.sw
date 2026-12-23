-- An interpreter for a small language: integers, booleans, lists (`nil`,
-- `cons`, `head`, `tail`, `isempty`), `let` and `let rec`, `if`, functions
-- and closures. There is no mutable store. Standard input holds programs
-- separated by lines of `---`; each is lexed, parsed and evaluated, and its
-- value or its first error printed. The argument (default 27) is what the
-- name `size` is bound to in every program.
import Std (Char, Fail, IO, Int, List, Map, Nat, Parse, Text)
import Std.Parse (char, nat)

-- Lexing.

type Token = | Num (value: Nat) | Name (text: Text) | Sym (text: Text)

def keywords: List Text :=
  ["let", "rec", "in", "if", "then", "else", "fn", "true", "false", "nil", "cons", "head", "tail", "isempty"]

def wordToken (word: Text): Token := if keywords.any (== word) then Sym word else Name word

def symbolToken (): {Parse Char} Token :=
  let symbol := Parse.pick [
    ("->", "->"),
    ("==", "=="),
    ("!=", "!="),
    ("<=", "<="),
    ("<", "<"),
    ("=", "="),
    ("+", "+"),
    ("-", "-"),
    ("*", "*"),
    ("/", "/"),
    ("%", "%"),
    ("(", "("),
    (")", ")"),
    (",", ",")
  ]
  Sym symbol

def isBlank (char: Char): Bool := char == ' ' ∨ char == '\n'

--| One token and the blanks after it.
def lexToken (): {Parse Char} Parse.Located Token :=
  let token := Parse.located (() =>
    Parse.oneOf [() => Num nat(), () => wordToken (Parse.takeWhile1 "a word" Char.isAsciiLetter), symbolToken])
  Parse.span isBlank
  token

def lexer (): {Parse Char} List (Parse.Located Token) :=
  Parse.span isBlank
  Parse.many lexToken

--| The offsets of the line breaks of a source, which turn a token's offset
--| into the line and column a message names.
def lineBreaks (source: Text): List Nat :=
  let found := source.toList.foldLeft (0, []) (state char =>
    (state.fst + 1, if char == '\n' then [state.fst, ..state.snd] else state.snd))
  found.snd.reverse

-- The syntax tree.

type Pos = { line: Nat, column: Nat }

def position (breaks: List Nat) (offset: Nat): Pos :=
  let before := breaks.takeWhile (lineBreak => lineBreak < offset)
  match before.reverse.head with
    | None => { line = 1, column = offset + 1 }
    | Some last => { line = before.length + 1, column = offset - last }

type Operator =
  | Plus
  | Minus
  | Times
  | Divide
  | Modulo
  | Same
  | Different
  | Less
  | AtMost

type Part = | First | Rest | IsEmpty

type Expr =
  | Number (value: Int)
  | Boolean (value: Bool)
  | EmptyList
  | Variable (name: Text) (at: Pos)
  | Binary (operator: Operator) (left: Expr) (right: Expr) (at: Pos)
  | Inspect (part: Part) (list: Expr) (at: Pos)
  | Construct (first: Expr) (rest: Expr)
  | Condition (guard: Expr) (yes: Expr) (no: Expr) (at: Pos)
  | Bind (name: Text) (value: Expr) (body: Expr)
  | BindRecursive (name: Text) (params: List Text) (function: Expr) (body: Expr)
  | Lambda (params: List Text) (body: Expr)
  | Call (function: Expr) (args: List Expr) (at: Pos)

-- Parsing.

def isSymbol (text: Text) (token: Parse.Located Token): Option () := if token.value == Sym text then Some () else None

def symbol (text: Text): {Parse (Parse.Located Token)} () := Parse.one "'${text}'" (isSymbol text)

def nameOf (token: Parse.Located Token): Option Text := token |> match some | { value = Name text, .. } => text

def name (): {Parse (Parse.Located Token)} Text := Parse.one "a name" nameOf

def numberOf (token: Parse.Located Token): Option Nat := token |> match some | { value = Num value, .. } => value

--| Where the next token is.
def here (breaks: List Nat): {Parse (Parse.Located Token)} Pos := match Parse.peek() with
  | Some token => position breaks token.offset
  | None => { line = breaks.length + 1, column = 1 }

def nameList (): {Parse (Parse.Located Token)} List Text :=
  symbol "("
  let names := Parse.sepBy name (() => symbol ",")
  symbol ")"
  names

def operator (breaks: List Nat) (text: Text) (kind: Operator): {Parse (Parse.Located Token)} (Expr → Expr → Expr) :=
  let at := here breaks
  symbol text
  (left right => Binary kind left right at)

def expression (breaks: List Nat): {Parse (Parse.Located Token)} Expr := Parse.recursive (self =>
  let parenthesised := () =>
    symbol "("
    let inner := self()
    symbol ")"
    inner
  let inspect := (keyword: Text) (part: Part) =>
    let at := here breaks
    symbol keyword
    Inspect part parenthesised() at
  let atom := () =>
    Parse.oneOf [
      () => Number (Parse.one "a number" numberOf).toInt,
      () =>
        let at := here breaks
        Variable name() at,
      () =>
        symbol "true"
        Boolean True,
      () =>
        symbol "false"
        Boolean False,
      () =>
        symbol "nil"
        EmptyList,
      () =>
        symbol "cons"
        symbol "("
        let first := self()
        symbol ","
        let rest := self()
        symbol ")"
        Construct first rest,
      () => inspect "head" First,
      () => inspect "tail" Rest,
      () => inspect "isempty" IsEmpty,
      parenthesised
    ]
  let application := () =>
    let function := atom()
    let calls := Parse.many (() =>
      let at := here breaks
      symbol "("
      let args := Parse.sepBy self (() => symbol ",")
      symbol ")"
      (args, at))
    calls.foldLeft function (callee call => Call callee call.fst call.snd)
  let term := () =>
    Parse.chainLeft application (() =>
      Parse.oneOf [() => operator breaks "*" Times, () => operator breaks "/" Divide, () => operator breaks "%" Modulo])
  let sum := () =>
    Parse.chainLeft term (() => Parse.oneOf [() => operator breaks "+" Plus, () => operator breaks "-" Minus])
  let comparison := () =>
    let left := sum()
    let compared := Parse.optional (() =>
      let join := Parse.oneOf [
        () => operator breaks "==" Same,
        () => operator breaks "!=" Different,
        () => operator breaks "<=" AtMost,
        () => operator breaks "<" Less
      ]
      (join, sum()))
    match compared with
      | Some (join, right) => join left right
      | None => left
  let letForm := () =>
    symbol "let"
    let recursive := Parse.optional (() => symbol "rec")
    let bound := name()
    let params := Parse.optional nameList
    symbol "="
    let value := self()
    symbol "in"
    let body := self()
    match recursive, params with
      | Some _, Some names => BindRecursive bound names value body
      | Some _, None => Parse.fail "'let rec' needs parameters"
      | None, Some names => Bind bound (Lambda names value) body
      | None, None => Bind bound value body
  let lambda := () =>
    symbol "fn"
    let params := nameList()
    symbol "->"
    Lambda params self()
  let conditional := () =>
    let at := here breaks
    symbol "if"
    let guard := self()
    symbol "then"
    let yes := self()
    symbol "else"
    Condition guard yes self() at
  Parse.oneOf [letForm, lambda, conditional, comparison])

def parseProgram (source: Text): {Fail} Expr := Parse.tokensWith source (() => (lexer(), lineBreaks source)) expression

-- Evaluating.

-- An environment is the tree under a `Map`: a data type can't be recursive
-- through `Map` itself, which is a quotient.
type Value =
  | IntValue (value: Int)
  | BoolValue (value: Bool)
  | NilValue
  | ConsValue (first: Value) (rest: Value)
  | Closure (self: Option Text) (params: List Text) (body: Expr) (env: Map.Tree Text Value)

def bindName (env: Map.Tree Text Value) (bound: Text) (value: Value): Map.Tree Text Value :=
  Map.Tree.insertWith (new _ => new) bound value env

def failAt (at: Pos) (message: Text): {Fail} a := Fail.fail "line ${at.line}, column ${at.column}: ${message}"

def integer (at: Pos) (value: Value): {Fail} Int := match value with
  | IntValue n => n
  | _ => failAt at "type mismatch: expected an integer"

def apply (at: Pos) (operator: Operator) (x y: Int): {Fail} Value := match operator with
  | Plus => IntValue (x + y)
  | Minus => IntValue (x - y)
  | Times => IntValue (x * y)
  | Divide => if y == 0 then failAt at "division by zero" else IntValue (x / y)
  | Modulo => if y == 0 then failAt at "division by zero" else IntValue (x % y)
  | Same => BoolValue (x == y)
  | Different => BoolValue (x != y)
  | Less => BoolValue (x < y)
  | AtMost => BoolValue (x <= y)

-- The interpreted language can loop for ever, so no measure shows that
-- evaluation ends: it is `Partial`.
def eval (env: Map.Tree Text Value) (expr: Expr): {Fail, Partial} Value := match expr with
  | Number n => IntValue n
  | Boolean b => BoolValue b
  | EmptyList => NilValue
  | Variable bound at =>
    match Map.Tree.get bound env with
      | Some value => value
      | None => failAt at "unbound name '${bound}'"
  | Binary operator left right at =>
    let x := eval env left
    let y := eval env right
    apply at operator (integer at x) (integer at y)
  | Inspect part list at =>
    match eval env list with
      | NilValue =>
        match part with
          | IsEmpty => BoolValue True
          | _ => failAt at "the list is empty"
      | ConsValue first rest =>
        match part with
          | First => first
          | Rest => rest
          | IsEmpty => BoolValue False
      | _ => failAt at "type mismatch: expected a list"
  | Construct first rest =>
    let x := eval env first
    let y := eval env rest
    ConsValue x y
  | Condition guard yes no at =>
    match eval env guard with
      | BoolValue True => eval env yes
      | BoolValue False => eval env no
      | _ => failAt at "type mismatch: expected a boolean"
  | Bind bound value body => eval (bindName env bound (eval env value)) body
  | BindRecursive bound params function body =>
    eval (bindName env bound (Closure (Some bound) params function env)) body
  | Lambda params body => Closure None params body env
  | Call function args at =>
    let callee := eval env function
    let values := args.map (arg => eval env arg)
    match callee with
      | Closure self params body captured =>
        if params.length != values.length then
          failAt at "wrong argument count: expected ${params.length}, got ${values.length}"
        else
          let outer := match self with
            | Some own => bindName captured own callee
            | None => captured
          let inner := (params.zip values).foldLeft outer (bound pair => bindName bound pair.fst pair.snd)
          eval inner body
      | _ => failAt at "type mismatch: expected a function"

def render (value: Value): {Partial} Text := match value with
  | IntValue n => "${n}"
  | BoolValue b => if b then "true" else "false"
  | NilValue => "[]"
  | ConsValue first rest => "[${render first}${renderRest rest}]"
  | Closure _ _ _ _ => "<function>"

def renderRest (value: Value): {Partial} Text := match value with
  | ConsValue first rest => ", ${render first}${renderRest rest}"
  | _ => ""

def run (size: Int) (source: Text): {Fail, Partial} Text :=
  let program := parseProgram source
  render (eval (bindName Map.Tree.Tip "size" (IntValue size)) program)

def main(): {IO, Fail, Partial} () :=
  let size := match IO.args() with
    | [] => 27
    | [text] => Fail.need text.toNat "expected no arguments, or a size"
    | _ => Fail.fail "expected no arguments, or a size"
  IO.readAll().splitOn "---\n"
    |> .foldLeft () (_ source =>
      match Fail.toResult (() => run size.toInt source) with
        | Ok shown => IO.print shown
        | Err message => IO.print "error: ${message}")
