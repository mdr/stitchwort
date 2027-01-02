-- The type checker: each variable keeps the kind of its first assignment, and
-- is read only where every way there has assigned it.
namespace Tiny
import Std (Bool, List, Map, Result, Text)

-- `sure` is `False` for a variable that only some of the ways here assign.
type Slot = { kind: Kind, sure: Bool }

type Kinds = Map Text Slot

type TypeError =
  | Mismatch (wanted: Kind) (found: Kind) (at: Expr)
  | NeverSet (name: Text)
  | MaybeUnset (name: Text)
  | KindChanged (name: Text) (before: Kind) (after: Kind)

def Op.result: Op → Kind
  | Plus | Minus | Times | Over | Rest => Numbers
  | Below | AtMost | Same => Truths

-- The kind found, if it is the one wanted.
def expect (wanted: Kind) (at: Expr) (found: Result Kind TypeError): Result Kind TypeError := match wanted, found with
  | _, Err e => Err e
  | Numbers, Ok Numbers => Ok Numbers
  | Truths, Ok Truths => Ok Truths
  | Numbers, Ok Truths => Err (Mismatch Numbers Truths at)
  | Truths, Ok Numbers => Err (Mismatch Truths Numbers at)

def Expr.kind (expr: Expr) (kinds: Kinds): Result Kind TypeError := match expr with
  | Lit v => Ok v.kind
  | Var name =>
    match kinds.get name with
      | None => Err (NeverSet name)
      | Some { kind, sure = True } => Ok kind
      | Some { kind = _, sure = False } => Err (MaybeUnset name)
  | Bin op l r =>
    match expect Numbers l (l.kind kinds) with
      | Err e => Err e
      | Ok _ =>
        match expect Numbers r (r.kind kinds) with
          | Err e => Err e
          | Ok _ => Ok op.result
  | Not inner => expect Truths inner (inner.kind kinds)
  | AndAlso l r | OrElse l r =>
    match expect Truths l (l.kind kinds) with
      | Err e => Err e
      | Ok _ => expect Truths r (r.kind kinds)

-- What is known after one of two ways was taken. A variable of both must have
-- one kind; a variable of one of them may be unset.
def Kinds.join (a b: Kinds): Result Kinds TypeError :=
  let onlyInB := b.filter (name _ => (a.get name).isNone) |> .map (slot => { slot | sure = False })
  Kinds.joinOnto onlyInB b a.toList

def Kinds.joinOnto (joined b: Kinds) (slots: List (Text, Slot)): Result Kinds TypeError := match slots with
  | [] => Ok joined
  | [(name, slot), ..rest] =>
    match b.get name with
      | None => Kinds.joinOnto (joined.insert name { slot | sure = False }) b rest
      | Some other =>
        if slot.kind == other.kind then
          Kinds.joinOnto (joined.insert name { slot | sure = slot.sure && other.sure }) b rest
        else Err (KindChanged name slot.kind other.kind)

def Stmt.check (stmt: Stmt) (kinds: Kinds): Result Kinds TypeError := match stmt with
  | Assign name value =>
    match value.kind kinds with
      | Err e => Err e
      | Ok kind =>
        match kinds.get name with
          | None => Ok (kinds.insert name { kind, sure = True })
          | Some before =>
            if before.kind == kind then Ok (kinds.insert name { kind, sure = True })
            else Err (KindChanged name before.kind kind)
  | Print value =>
    match value.kind kinds with
      | Err e => Err e
      | Ok _ => Ok kinds
  | If condition yes no =>
    match expect Truths condition (condition.kind kinds) with
      | Err e => Err e
      | Ok _ =>
        match Stmt.checkAll yes kinds with
          | Err e => Err e
          | Ok afterYes =>
            match Stmt.checkAll no kinds with
              | Err e => Err e
              | Ok afterNo => Kinds.join afterYes afterNo
  | While condition body =>
    match expect Truths condition (condition.kind kinds) with
      | Err e => Err e
      | Ok _ =>
        match Stmt.checkAll body kinds with
          | Err e => Err e
          | Ok afterBody => Kinds.join kinds afterBody

def Stmt.checkAll (stmts: List Stmt) (kinds: Kinds): Result Kinds TypeError := match stmts with
  | [] => Ok kinds
  | [first, ..rest] =>
    match first.check kinds with
      | Err e => Err e
      | Ok next => Stmt.checkAll rest next

def Program.check (program: Program): Result Kinds TypeError := Stmt.checkAll program Map.empty
