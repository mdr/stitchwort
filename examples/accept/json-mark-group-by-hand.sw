-- Marked types that hold each other, beside the codecs a person would write
-- for them: a record with a proof field and a default that holds another of
-- the group, a `new` type, and a union with its own tag key. The mark's shapes
-- and data are the same, and each hand-written codec, a copy of what the mark
-- generates, is proved to read back every value it writes.

import Std (Decidable, Json, List, Nat, Option, Result, SafeNat, Text)
import Std.Described (Data, Refusal, Shape)
import Std.Described.Data (DCase, DList, DText)
import Std.Described.Shape (SList, SOption, SRecord, SRef, SText, SUnion)

@[json]
type Steps = new List Step

@[json]
type Block = {
  title: Text,
  size: SafeNat,
  some: 0 < size.value,
  body: Steps := Steps []
}

@[json, json.tag "do"]
type Step = | Say (text: Text) | Inner (block: Block) (next: Option Step)

-- to data

def Steps.to: Steps → Data
  | Steps steps => DList (Steps.items steps)

def Steps.items: List Step → List Data
  | [] => []
  | [x, ..xs] => [Step.to x, ..Steps.items xs]

def Block.to: Block → Data
  | { title, size, body, .. } =>
    DCase 0 [DText title, (Json.Codec.described: Std.Described SafeNat).toData size, Steps.to body]

def Step.to: Step → Data
  | Say text => DCase 0 [DText text]
  | Inner block next => DCase 1 [Block.to block, Step.nextTo next]

def Step.nextTo: Option Step → Data
  | None => DCase 0 []
  | Some x => DCase 1 [Step.to x]

-- back

def Steps.from: Data → Result Steps Refusal := data => (Steps.fromList data).flatMap (steps => Ok (Steps steps))

def Steps.fromList: Data → Result (List Step) Refusal
  | DList xs => Steps.read 0 xs
  | _ => Std.Described.notA "List"

def Steps.read: Nat → List Data → Result (List Step) Refusal
  | _, [] => Ok []
  | i, [x, ..xs] => Std.Described.consItem i (Step.from x) (Steps.read (i + 1) xs)

def Block.from: Data → Result Block Refusal
  | DCase 0 [d0, d1, d3] =>
    let c0: Std.Described Text := Json.Codec.described
    let c1: Std.Described SafeNat := Json.Codec.described
    (Std.Described.inField "title" (c0.fromData d0)).flatMap (title =>
      (Std.Described.inField "size" (c1.fromData d1)).flatMap (size =>
        if some: 0 < size.value then
          (Std.Described.inField "body" (Steps.from d3)).flatMap (body => Ok { title, size, some, body })
        else Std.Described.refuseRule "`Block` needs 0 < size.value"))
  | _ => Std.Described.notA "Block"

def Step.from: Data → Result Step Refusal
  | DCase 0 [d0] =>
    let c0: Std.Described Text := Json.Codec.described
    (Std.Described.inField "text" (c0.fromData d0)).flatMap (text => Ok (Say text))
  | DCase 1 [d0, d1] => (Std.Described.inField "block" (Block.from d0)).flatMap (block =>
    (Std.Described.inField "next" (Step.nextFrom d1)).flatMap (next => Ok (Inner block next)))
  | _ => Std.Described.notA "Step"

def Step.nextFrom: Data → Result (Option Step) Refusal
  | DCase 0 [] => Ok None
  | DCase 1 [x] => (Step.from x).map Some
  | _ => Std.Described.notA "Option"

-- the shapes: each type's own, with the one it is inside by name

def Block.around: Shape → Shape := steps =>
  SRecord "Block" [
    { name = "title", shape = SText },
    { name = "size", shape = (Json.Codec.described: Std.Described SafeNat).shape },
    { name = "body", shape = SList steps, default = Some (DList []) }
  ]

def Step.around: Shape → Shape := block =>
  SUnion "Step" "do" [
    { tag = "Say", fields = [{ name = "text", shape = SText }] },
    { tag = "Inner", fields = [{ name = "block", shape = block }, { name = "next", shape = SOption (SRef "Step") }] }
  ]

def Block.shape: Shape := Block.around (Step.around (SRef "Block"))
def Step.shape: Shape := Step.around (Block.around (SRef "Step"))
def Steps.shape: Shape := SList Step.shape

def Block.byHand: Std.Described Block := { shape = Block.shape, toData = Block.to, fromData = Block.from }
def Step.byHand: Std.Described Step := { shape = Step.shape, toData = Step.to, fromData = Step.from }
def Steps.byHand: Std.Described Steps := { shape = Steps.shape, toData = Steps.to, fromData = Steps.from }

-- each reads back

theorem Block.back ∀ (x: Block): Block.from (Block.to x) = Ok x := match x with
  | { title, size, some, body = Steps steps } =>
    rewrite Json.faithfulSafeNat.back size then
      Decidable.elimEq _ _ _ _ (_ => rewrite Steps.readBack 0 steps) (over => (over some).impossible)

theorem Steps.readBack ∀ (i: Nat) (xs: List Step): Steps.read i (Steps.items xs) = Ok xs := match xs with
  | [] => byComputing
  | [x, ..rest] => rewrite Step.back x, Steps.readBack (i + 1) rest

theorem Step.back ∀ (x: Step): Step.from (Step.to x) = Ok x := match x with
  | Say text => byComputing
  | Inner block None => rewrite Block.back block
  | Inner block (Some next) => rewrite Block.back block, Step.back next

-- and its data is laid out as its shape says: a block's in any scope, a
-- step's inside a block wherever `Block` means that shape, and so round

theorem Block.fits ∀ (scope: Std.Described.Scope) (x: Block): Json.fits scope Block.shape (Block.to x) := match x with
  | { title, size, some, body = Steps steps } =>
    rewrite Json.faithfulSafeNat.fits (scope.inside Block.shape) size,
        Step.itemsFitIn (scope.inside Block.shape) byComputing steps

theorem Step.itemsFitIn ∀ (scope: Std.Described.Scope)
    (outer: scope.resolve (SRef "Block") = Block.shape) (xs: List Step):
    Json.fitsItems scope (Step.around (SRef "Block")) (Steps.items xs) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite Step.fitsIn scope outer x, Step.itemsFitIn scope outer rest

theorem Step.fitsIn ∀ (scope: Std.Described.Scope)
    (outer: scope.resolve (SRef "Block") = Block.shape) (x: Step):
    Json.fits scope (Step.around (SRef "Block")) (Step.to x) :=
  match x with
    | Say text => byComputing
    | Inner block None => rewrite outer, Block.fits (scope.inside (Step.around (SRef "Block"))) block
    | Inner block (Some next) =>
      rewrite outer,
          Block.fits (scope.inside (Step.around (SRef "Block"))) block,
          Step.fitsIn (scope.inside (Step.around (SRef "Block"))) outer next

theorem Step.fits ∀ (scope: Std.Described.Scope) (x: Step): Json.fits scope Step.shape (Step.to x) := match x with
  | Say text => byComputing
  | Inner block None => rewrite Block.fitsIn (scope.inside Step.shape) byComputing block
  | Inner block (Some next) =>
    rewrite Block.fitsIn (scope.inside Step.shape) byComputing block, Step.fits (scope.inside Step.shape) next

theorem Block.fitsIn ∀ (scope: Std.Described.Scope)
    (outer: scope.resolve (SRef "Step") = Step.shape) (x: Block):
    Json.fits scope (Block.around (SRef "Step")) (Block.to x) :=
  match x with
    | { title, size, some, body = Steps steps } =>
      rewrite Json.faithfulSafeNat.fits (scope.inside (Block.around (SRef "Step"))) size,
          outer,
          Step.itemsFit (scope.inside (Block.around (SRef "Step"))) steps

theorem Step.itemsFit ∀ (scope: Std.Described.Scope) (xs: List Step):
    Json.fitsItems scope Step.shape (Steps.items xs) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] => rewrite Step.fits scope x, Step.itemsFit scope rest

-- so each is faithful

def Block.codec: Json.Codec Block := { described = Block.byHand }
def Step.codec: Json.Codec Step := { described = Step.byHand }
def Steps.codec: Json.Codec Steps := { described = Steps.byHand }

theorem Block.faithful: Json.Faithful Block Block.codec := { whole = byComputing, fits = Block.fits, back = Block.back }

theorem Step.faithful: Json.Faithful Step Step.codec := { whole = byComputing, fits = Step.fits, back = Step.back }

theorem Steps.faithful: Json.Faithful Steps Steps.codec := {
  whole = byComputing,
  fits = (scope => match | Steps steps => Step.itemsFit scope steps),
  back = (match | Steps steps => rewrite Steps.readBack 0 steps)
}

-- what the mark makes is this

def sample: Block := {
  title = "a",
  size = 2,
  some = byComputing,
  body = Steps [
    Say "x",
    Inner { title = "b", size = 1, some = byComputing, body = Steps [] } (Some (Say "y")),
    Inner { title = "c", size = 1, some = byComputing, body = Steps [Say "z"] } None
  ]
}

def marked [a: Type] [auto Json.Codec a]: Std.Described a := Json.Codec.described

test "a block's shape" := (marked: Std.Described Block).shape == Block.shape
test "a step's shape" := (marked: Std.Described Step).shape == Step.shape
test "the steps' shape" := (marked: Std.Described Steps).shape == Steps.shape
test "a block's data" := (marked: Std.Described Block).toData sample == Block.to sample
test "the steps' data" := (marked: Std.Described Steps).toData sample.body == Steps.to sample.body
test "a block back" := (marked: Std.Described Block).fromData (Block.to sample) == Block.from (Block.to sample)
test "the block" := Block.from (Block.to sample) == Ok sample
