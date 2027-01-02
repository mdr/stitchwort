-- The language: values, expressions and statements.
namespace Tiny
import Std (Bool, Int, List, Text)

type Value = | Number (number: Int) | Truth (truth: Bool)

def Value.text: Value → Text
  | Number n => "${n}"
  | Truth True => "true"
  | Truth False => "false"

type Op = | Plus | Minus | Times | Over | Rest | Below | AtMost | Same

-- `AndAlso` and `OrElse` look at their right side only when the left one
-- doesn't settle the answer.
type Expr =
  | Lit (value: Value)
  | Var (name: Text)
  | Bin (op: Op) (left: Expr) (right: Expr)
  | Not (inner: Expr)
  | AndAlso (left: Expr) (right: Expr)
  | OrElse (left: Expr) (right: Expr)

type Stmt =
  | Assign (name: Text) (value: Expr)
  | Print (value: Expr)
  | If (condition: Expr) (yes: List Stmt) (no: List Stmt)
  | While (condition: Expr) (body: List Stmt)

type Program = List Stmt
