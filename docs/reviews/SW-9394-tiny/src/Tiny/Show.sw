-- The printer: an expression or a program as tokens, then as text. Every
-- operator inside another has brackets.
namespace Tiny
import Std (List, Text)

def Token.text: Token → Text
  | Num n => n.toText
  | Name name => name
  | Key text => text

def Value.tokens: Value → List Token
  | Number n => if n < 0 then [Key "-", Num n.natAbs] else [Num n.natAbs]
  | Truth True => [Key "true"]
  | Truth False => [Key "false"]

def Op.symbol: Op → Text
  | Plus => "+"
  | Minus => "-"
  | Times => "*"
  | Over => "/"
  | Rest => "%"
  | Below => "<"
  | AtMost => "<="
  | Same => "=="

def bracketed (tokens: List Token): List Token := [Key "(", ..tokens ++ [Key ")"]]

-- `inner` is for a place where only an atom can stand.
def Expr.tokensIn (expr: Expr) (inner: Bool): List Token := match expr with
  | Lit v => v.tokens
  | Var name => [Name name]
  | Bin op l r => wrap inner (l.tokensIn True ++ [Key op.symbol, ..r.tokensIn True])
  | Not e => wrap inner [Key "not", ..e.tokensIn True]
  | AndAlso l r => wrap inner (l.tokensIn True ++ [Key "and", ..r.tokensIn True])
  | OrElse l r => wrap inner (l.tokensIn True ++ [Key "or", ..r.tokensIn True])

def wrap (inner: Bool) (tokens: List Token): List Token := if inner then bracketed tokens else tokens

def Expr.tokens (e: Expr): List Token := e.tokensIn False

def Expr.text (e: Expr): Text := e.tokens.map .text |> .joinWith " "

def indent (depth: Nat): Text := "  ".repeat depth

def Stmt.lines (stmt: Stmt) (depth: Nat): List Text := match stmt with
  | Assign name value => ["${indent depth}${name} = ${value.text}"]
  | Print value => ["${indent depth}print ${value.text}"]
  | If condition yes [] =>
    ["${indent depth}if ${condition.text} {", ..Stmt.linesAll yes (depth + 1), "${indent depth}}"]
  | If condition yes no => [
    "${indent depth}if ${condition.text} {",
    ..Stmt.linesAll yes (depth + 1),
    "${indent depth}} else {",
    ..Stmt.linesAll no (depth + 1),
    "${indent depth}}"
  ]
  | While condition body =>
    ["${indent depth}while ${condition.text} {", ..Stmt.linesAll body (depth + 1), "${indent depth}}"]

def Stmt.linesAll (stmts: List Stmt) (depth: Nat): List Text := match stmts with
  | [] => []
  | [first, ..rest] => first.lines depth ++ Stmt.linesAll rest depth

def Program.text (program: Program): Text := Stmt.linesAll program 0 |> .map (line => "${line}\n") |> Text.concat
