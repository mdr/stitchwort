-- The optimiser, on the syntax tree.
namespace Tiny
import Std (Bool, List)

-- `op` of two optimised sides.
def simplify (op: Op) (left right: Expr): Expr := match op, left, right with
  | op, Lit a, Lit b =>
    match op.apply a b with
      | Ok v => Lit v
      | Err _ => Bin op (Lit a) (Lit b)
  | Plus, e, Lit (Number 0) => e
  | Plus, Lit (Number 0), e => e
  | Minus, e, Lit (Number 0) => e
  | Times, e, Lit (Number 1) => e
  | Times, Lit (Number 1), e => e
  | Over, e, Lit (Number 1) => e
  | op, l, r => Bin op l r

def Expr.optimise: Expr → Expr
  | Lit v => Lit v
  | Var name => Var name
  | Bin op l r => simplify op l.optimise r.optimise
  | Not inner =>
    match inner.optimise with
      | Lit (Truth b) => Lit (Truth (not b))
      | e => Not e
  | AndAlso l r =>
    match l.optimise with
      | Lit (Truth True) => r.optimise
      | Lit (Truth False) => Lit (Truth False)
      | e => AndAlso e r.optimise
  | OrElse l r =>
    match l.optimise with
      | Lit (Truth True) => Lit (Truth True)
      | Lit (Truth False) => r.optimise
      | e => OrElse e r.optimise

-- A statement may become none or several: `if true` is its first branch.
def Stmt.optimise (stmt: Stmt): List Stmt := match stmt with
  | Assign name value => [Assign name value.optimise]
  | Print value => [Print value.optimise]
  | If condition yes no =>
    match condition.optimise with
      | Lit (Truth True) => Stmt.optimiseAll yes
      | Lit (Truth False) => Stmt.optimiseAll no
      | c => [If c (Stmt.optimiseAll yes) (Stmt.optimiseAll no)]
  | While condition body =>
    match condition.optimise with
      | Lit (Truth False) => []
      | c => [While c (Stmt.optimiseAll body)]

def Stmt.optimiseAll (stmts: List Stmt): List Stmt := match stmts with
  | [] => []
  | [first, ..rest] => Stmt.optimise first ++ Stmt.optimiseAll rest
