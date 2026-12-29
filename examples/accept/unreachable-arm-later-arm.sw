-- expect-warning: W-UNREACHABLE
-- An arm that can be deleted only with a later one, which would take its
-- case (SW-4103). `| _, never` proves its cases from `never: Void`; with
-- `| Paren _, _` alone deleted it would have the case of `Paren` too, where
-- `never` is a list's equation, and not check. So the warning marks it. With
-- both deleted the `match` checks, as `onlyCall` shows.
import Std (Bool, List, Nat, Void)

type Expr = | Call (n: Nat) | Paren (n: Nat) | Hole

def isCall: Expr → Bool := matches | Call _

def Spelt: Expr → List Nat → Prop
  | Call n, read => read = [n]
  | Paren n, read => read = [0, n, 0]
  | Hole, _ => Void

theorem call ∀ (expr: Expr) (read: List Nat) (spelt: Spelt expr read) (called: isCall expr): read.length = 1 :=
  match expr, spelt with
    | Call _, isRead => rewrite isRead
    | Paren _, _ => (Bool.falseNotTrue called).impossible
    | _, never => never.impossible

theorem onlyCall ∀ (expr: Expr) (read: List Nat) (spelt: Spelt expr read) (called: isCall expr): read.length = 1 :=
  match expr, spelt with | Call _, isRead => rewrite isRead
