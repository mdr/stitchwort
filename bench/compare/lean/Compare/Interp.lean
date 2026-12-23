import Std.Data.TreeMap.Raw
import Std.Internal.Parsec.String

-- An interpreter for a small language: integers, booleans, lists (`nil`,
-- `cons`, `head`, `tail`, `isempty`), `let` and `let rec`, `if`, functions
-- and closures. There is no mutable store. Standard input holds programs
-- separated by lines of `---`; each is lexed, parsed and evaluated, and its
-- value or its first error printed. The argument (default 27) is what the
-- name `size` is bound to in every program.
--
-- Idioms: parser combinators from `Std.Internal.Parsec`, which ships with
-- Lean but is in its `Internal` namespace, used on the text to lex and, with
-- an `Input` instance for an array of tokens, to parse; `mutual` `partial
-- def`s for the grammar and the evaluator (lean-lang.org/doc/reference/latest/,
-- "Recursive Definitions"); failure in `Except String` with `do` ("Functors,
-- Monads and do-Notation"); and `Std.TreeMap.Raw`, the form of `Std.TreeMap`
-- a type can hold itself inside ("Maps and Sets").

open Std.Internal.Parsec Std.Internal.Parsec.String

-- Lexing.

inductive Token where
  | num (value : Nat)
  | name (text : String)
  | sym (text : String)
  deriving DecidableEq, Inhabited

structure Located where
  value : Token
  offset : Nat
  deriving DecidableEq, Inhabited

def keywords : List String :=
  ["let", "rec", "in", "if", "then", "else", "fn", "true", "false", "nil", "cons", "head", "tail", "isempty"]

def wordToken (word : String) : Token := if keywords.contains word then .sym word else .name word

def symbolToken : Parser Token :=
  .sym <$>
    (pstring "->" <|> pstring "==" <|> pstring "!=" <|> pstring "<=" <|> pstring "<" <|> pstring "="
      <|> pstring "+" <|> pstring "-" <|> pstring "*" <|> pstring "/" <|> pstring "%"
      <|> pstring "(" <|> pstring ")" <|> pstring ",")

def offset : Parser Nat := fun it => .success it it.2.offset.byteIdx

def lexToken : Parser Located := do
  let start ← offset
  let value ← (.num <$> digits) <|> (wordToken <$> many1Chars asciiLetter) <|> symbolToken
  ws
  return { value, offset := start }

def lexer : Parser (Array Located) := do
  ws
  let tokens ← many lexToken
  eof
  return tokens

-- The offsets of the line breaks of a source, which turn a token's offset
-- into the line and column a message names.
def lineBreaks (source : String) : List Nat :=
  let found := source.foldl (fun (offset, breaks) char =>
    (offset + 1, if char == '\n' then offset :: breaks else breaks)) (0, [])
  found.2.reverse

-- The syntax tree.

structure Pos where
  line : Nat
  column : Nat
  deriving Inhabited

def position (breaks : List Nat) (offset : Nat) : Pos :=
  let before := breaks.takeWhile (· < offset)
  match before.getLast? with
  | none => { line := 1, column := offset + 1 }
  | some last => { line := before.length + 1, column := offset - last }

inductive Operator where
  | plus | minus | times | divide | modulo | same | different | less | atMost
  deriving Inhabited

inductive Part where
  | first | rest | isEmpty
  deriving Inhabited

inductive Expr where
  | number (value : Int)
  | boolean (value : Bool)
  | emptyList
  | variable (name : String) (pos : Pos)
  | binary (operator : Operator) (left right : Expr) (pos : Pos)
  | inspect (part : Part) (list : Expr) (pos : Pos)
  | construct (first rest : Expr)
  | condition (guard yes no : Expr) (pos : Pos)
  | bind (name : String) (value body : Expr)
  | bindRecursive (name : String) (params : List String) (function body : Expr)
  | lambda (params : List String) (body : Expr)
  | call (function : Expr) (args : List Expr) (pos : Pos)
  deriving Inhabited

-- Parsing.

structure Tokens where
  all : Array Located
  index : Nat

instance : Input Tokens Located Nat where
  pos tokens := tokens.index
  next tokens := { tokens with index := tokens.index + 1 }
  curr tokens := tokens.all[tokens.index]!
  hasNext tokens := tokens.index < tokens.all.size
  next' tokens _ := { tokens with index := tokens.index + 1 }
  curr' tokens h := tokens.all[tokens.index]'(of_decide_eq_true h)

abbrev TokenParser := Std.Internal.Parsec Tokens

def symbol (text : String) : TokenParser Unit :=
  discard <| satisfy (fun token => token.value == .sym text)

def name : TokenParser String := attempt do
  match (← any).value with
  | .name text => return text
  | _ => fail "expected a name"

def number : TokenParser Nat := attempt do
  match (← any (ι := Tokens)).value with
  | .num value => return value
  | _ => fail "expected a number"

-- Where the next token is.
def here (breaks : List Nat) : TokenParser Pos := do
  match ← peek? (ι := Tokens) with
  | some token => return position breaks token.offset
  | none => return { line := breaks.length + 1, column := 1 }

def sepBy (item : TokenParser α) (separator : TokenParser Unit) : TokenParser (List α) := do
  match ← optional item with
  | some first => return first :: (← many (separator *> item)).toList
  | none => return []

def nameList : TokenParser (List String) := do
  symbol "("
  let names ← sepBy name (symbol ",")
  symbol ")"
  return names

def operator (breaks : List Nat) (text : String) (kind : Operator) : TokenParser (Expr → Expr → Expr) := do
  let pos ← here breaks
  symbol text
  return fun left right => .binary kind left right pos

partial def chainRest (operand : TokenParser Expr) (operator : TokenParser (Expr → Expr → Expr))
    (left : Expr) : TokenParser Expr := do
  match ← optional operator with
  | some join => chainRest operand operator (join left (← operand))
  | none => return left

def chainLeft (operand : TokenParser Expr) (operator : TokenParser (Expr → Expr → Expr)) : TokenParser Expr := do
  chainRest operand operator (← operand)

mutual

partial def parenthesised (breaks : List Nat) : TokenParser Expr := do
  symbol "("
  let inner ← expression breaks
  symbol ")"
  return inner

partial def inspect (breaks : List Nat) (keyword : String) (part : Part) : TokenParser Expr := do
  let pos ← here breaks
  symbol keyword
  return .inspect part (← parenthesised breaks) pos

partial def atom (breaks : List Nat) : TokenParser Expr :=
  (.number <$> Int.ofNat <$> number)
  <|> (do
    let pos ← here breaks
    return .variable (← name) pos)
  <|> (symbol "true" *> pure (.boolean true))
  <|> (symbol "false" *> pure (.boolean false))
  <|> (symbol "nil" *> pure .emptyList)
  <|> (do
    symbol "cons"
    symbol "("
    let first ← expression breaks
    symbol ","
    let rest ← expression breaks
    symbol ")"
    return .construct first rest)
  <|> inspect breaks "head" .first
  <|> inspect breaks "tail" .rest
  <|> inspect breaks "isempty" .isEmpty
  <|> parenthesised breaks

partial def application (breaks : List Nat) : TokenParser Expr := do
  let function ← atom breaks
  let calls ← many do
    let pos ← here breaks
    symbol "("
    let args ← sepBy (expression breaks) (symbol ",")
    symbol ")"
    return (args, pos)
  return calls.foldl (fun callee (args, pos) => .call callee args pos) function

partial def term (breaks : List Nat) : TokenParser Expr :=
  chainLeft (application breaks)
    (operator breaks "*" .times <|> operator breaks "/" .divide <|> operator breaks "%" .modulo)

partial def sum (breaks : List Nat) : TokenParser Expr :=
  chainLeft (term breaks) (operator breaks "+" .plus <|> operator breaks "-" .minus)

partial def comparison (breaks : List Nat) : TokenParser Expr := do
  let left ← sum breaks
  let compared ← optional do
    let join ←
      operator breaks "==" .same <|> operator breaks "!=" .different
        <|> operator breaks "<=" .atMost <|> operator breaks "<" .less
    return (join, ← sum breaks)
  match compared with
  | some (join, right) => return join left right
  | none => return left

partial def letForm (breaks : List Nat) : TokenParser Expr := do
  symbol "let"
  let recursive ← optional (symbol "rec")
  let bound ← name
  let params ← optional nameList
  symbol "="
  let value ← expression breaks
  symbol "in"
  let body ← expression breaks
  match recursive, params with
  | some _, some names => return .bindRecursive bound names value body
  | some _, none => fail "'let rec' needs parameters"
  | none, some names => return .bind bound (.lambda names value) body
  | none, none => return .bind bound value body

partial def lambda (breaks : List Nat) : TokenParser Expr := do
  symbol "fn"
  let params ← nameList
  symbol "->"
  return .lambda params (← expression breaks)

partial def conditional (breaks : List Nat) : TokenParser Expr := do
  let pos ← here breaks
  symbol "if"
  let guard ← expression breaks
  symbol "then"
  let yes ← expression breaks
  symbol "else"
  return .condition guard yes (← expression breaks) pos

partial def expression (breaks : List Nat) : TokenParser Expr :=
  letForm breaks <|> lambda breaks <|> conditional breaks <|> comparison breaks

end

def parseProgram (source : String) : Except String Expr := do
  let tokens ← Parser.run lexer source
  let breaks := lineBreaks source
  match (expression breaks <* eof (ι := Tokens)) { all := tokens, index := 0 } with
  | .success _ program => return program
  | .error rest error =>
    let pos := match tokens[rest.index]? with
      | some token => position breaks token.offset
      | none => { line := breaks.length + 1, column := 1 }
    throw s!"line {pos.line}, column {pos.column}: {error}"

-- Evaluating.

inductive Value where
  | int (value : Int)
  | bool (value : Bool)
  | nil
  | cons (first rest : Value)
  | closure (self : Option String) (params : List String) (body : Expr)
      (env : Std.TreeMap.Raw String Value compare)
  deriving Inhabited

abbrev Env := Std.TreeMap.Raw String Value compare

def failAt (pos : Pos) (message : String) : Except String α :=
  throw s!"line {pos.line}, column {pos.column}: {message}"

def integer (pos : Pos) : Value → Except String Int
  | .int n => return n
  | _ => failAt pos "type mismatch: expected an integer"

def apply (pos : Pos) (operator : Operator) (x y : Int) : Except String Value :=
  match operator with
  | .plus => return .int (x + y)
  | .minus => return .int (x - y)
  | .times => return .int (x * y)
  | .divide => if y == 0 then failAt pos "division by zero" else return .int (x / y)
  | .modulo => if y == 0 then failAt pos "division by zero" else return .int (x % y)
  | .same => return .bool (x == y)
  | .different => return .bool (x != y)
  | .less => return .bool (x < y)
  | .atMost => return .bool (x ≤ y)

partial def eval (env : Env) : Expr → Except String Value
  | .number n => return .int n
  | .boolean b => return .bool b
  | .emptyList => return .nil
  | .variable bound pos =>
    match env.get? bound with
    | some value => return value
    | none => failAt pos s!"unbound name '{bound}'"
  | .binary operator left right pos => do
    let x ← eval env left
    let y ← eval env right
    apply pos operator (← integer pos x) (← integer pos y)
  | .inspect part list pos => do
    match ← eval env list with
    | .nil =>
      match part with
      | .isEmpty => return .bool true
      | _ => failAt pos "the list is empty"
    | .cons first rest =>
      match part with
      | .first => return first
      | .rest => return rest
      | .isEmpty => return .bool false
    | _ => failAt pos "type mismatch: expected a list"
  | .construct first rest => do
    let x ← eval env first
    let y ← eval env rest
    return .cons x y
  | .condition guard yes no pos => do
    match ← eval env guard with
    | .bool true => eval env yes
    | .bool false => eval env no
    | _ => failAt pos "type mismatch: expected a boolean"
  | .bind bound value body => do
    eval (env.insert bound (← eval env value)) body
  | .bindRecursive bound params function body =>
    eval (env.insert bound (.closure (some bound) params function env)) body
  | .lambda params body => return .closure none params body env
  | .call function args pos => do
    let callee ← eval env function
    let values ← args.mapM (eval env)
    match callee with
    | .closure self params body captured =>
      if params.length != values.length then
        failAt pos s!"wrong argument count: expected {params.length}, got {values.length}"
      else
        let outer := match self with
          | some own => captured.insert own callee
          | none => captured
        let inner := (params.zip values).foldl (fun bound (name, value) => bound.insert name value) outer
        eval inner body
    | _ => failAt pos "type mismatch: expected a function"

mutual

partial def render : Value → String
  | .int n => toString n
  | .bool b => if b then "true" else "false"
  | .nil => "[]"
  | .cons first rest => s!"[{render first}{renderRest rest}]"
  | .closure .. => "<function>"

partial def renderRest : Value → String
  | .cons first rest => s!", {render first}{renderRest rest}"
  | _ => ""

end

def run (size : Int) (source : String) : Except String String := do
  let program ← parseProgram source
  return render (← eval (({} : Env).insert "size" (.int size)) program)

def main (args : List String) : IO Unit := do
  let size := match args with
    | [text] => text.toNat!
    | _ => 27
  let input ← (← IO.getStdin).readToEnd
  for source in input.splitOn "---\n" do
    match run size source with
    | .ok shown => IO.println shown
    | .error message => IO.println s!"error: {message}"
