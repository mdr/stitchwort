--| `Always property c`: every result `c` can finish with satisfies `property`,
--| whatever its operations answer. It is about the computation alone, so a
--| handler that answers and resumes needs one lemma, by induction on
--| `AlwaysTree` with `match reify`, to carry it to the handler's result.
--| `Always` computes, so a proof takes one argument per operation performed;
--| `alwaysBind` steps over a part that is stuck, such as a loop over a list of
--| unknown length.

import Effect (Comp, bind, bindAlways, SigMap, Effects, NoOp, NoRes, rowOp, rowRes, sigReply, translate, widenIn)
import Effect.Comp (Done, Call)
import Effect.AlwaysTreeOf (AlwaysDone, AlwaysCall)

--| Every result satisfies a property that always holds.
theorem Effect.alwaysUnit ∀ [op: Type] [res: op → Type] [a: Type]
    (computation: Comp op res a):
    Effect.Always (x => Unit) computation :=
  match computation with
    | Done x => Trivial
    | Call o rest => y => Effect.alwaysUnit (rest y)

--| Sequencing: running `computation` and then `next` always gives results satisfying `property`.
--| This holds if every result of `computation` satisfies `first`, and `next`
--| of any value satisfying `first` always gives results satisfying
--| `property`.
theorem Effect.alwaysBind ∀ [op: Type] [res: op → Type] [a b: Type] (first: a → Prop) (property: b → Prop)
    (next: a → Comp op res b)
    (computation: Comp op res a)
    (holds: Effect.Always first computation)
    (after: ∀ (x: a) => first x → Effect.Always property (next x)):
    Effect.Always property (bind computation next) :=
  match computation with
    | Done x => after x holds
    | Call o rest => y => Effect.alwaysBind first property next (rest y) (holds y) after

--| `Always` as data: a proof by induction on it may recurse on the proof for
--| the rest of the computation, which is smaller. A handler's lemma recurses
--| this way.
type Effect.AlwaysTreeOf (op: Type) (res: op → Type) (a: Type) (property: a → Prop): Comp op res a → Prop =
  | AlwaysDone (x: a) (holds: property x): Effect.AlwaysTreeOf op res a property (Done x)
  | AlwaysCall
      [o: op]
      [rest: res o → Comp op res a]
      (holds: ∀ (y: res o) => Effect.AlwaysTreeOf op res a property (rest y)): Effect.AlwaysTreeOf op res a property
    (Call o rest)

--| `AlwaysTreeOf`, with the signature found from the computation.
def Effect.AlwaysTree [op: Type] [res: op → Type] [a: Type] (property: a → Prop) (computation: Comp op res a): Prop :=
  Effect.AlwaysTreeOf op res a property computation

theorem Effect.Always.tree ∀ [op: Type] [res: op → Type] [a: Type] (property: a → Prop)
    (computation: Comp op res a)
    (holds: Effect.Always property computation):
    Effect.AlwaysTree property computation :=
  match computation with
    | Done x => AlwaysDone x holds
    | Call o rest => AlwaysCall (y => Effect.Always.tree property (rest y) (holds y))

--| The result of a finished computation satisfies the property.
theorem Effect.AlwaysTree.done ∀ [op: Type] [res: op → Type] [a: Type] (property: a → Prop) (x: a):
    Effect.AlwaysTree property (Done x: Comp op res a) → property x
  | AlwaysDone _ holds => holds

--| Sequencing a finished computation with a fact runs the rest on its
--| result and the fact.
theorem Effect.bindAlwaysDone ∀ [op: Type] [res: op → Type] [a b: Type] [property: a → Prop] (x: a) (holds: property x)
    (next: (x: a) → property x → Comp op res b):
    bindAlways (Done x: Comp op res a) holds next = next x holds :=
  byComputing

--| Sequencing with a fact: running `computation` and then `next` always
--| gives results satisfying `property`, if `next` always does when given
--| any result of `computation` and the fact about it. The twin of
--| [`Effect.alwaysBind`] for `bindAlways`.
theorem Effect.alwaysBindAlways ∀ [op: Type] [res: op → Type] [a b: Type] [first: a → Prop] (property: b → Prop)
    (next: (x: a) → first x → Comp op res b)
    (computation: Comp op res a)
    (holds: Effect.Always first computation)
    (after: ∀ (x: a) (fact: first x) => Effect.Always property (next x fact)):
    Effect.Always property (bindAlways computation holds next) :=
  match computation with
    | Done x => after x holds
    | Call o rest => y => Effect.alwaysBindAlways property next (rest y) (holds y) after

--| Moving a computation along a signature mapping keeps `Always`: the results
--| are the same, only the operations' names change, and an answer to a
--| translated operation is an answer to the original one. Stage 3 of
--| effectful let facts applies it to a call's spec when the elaborator
--| translates the call into a bigger row.
theorem Effect.alwaysTranslate ∀ [op1: Type] [res1: op1 → Type] [op2: Type] [res2: op2 → Type]
    [a: Type] (property: a → Prop)
    (m: SigMap op1 res1 op2 res2)
    (computation: Comp op1 res1 a)
    (holds: Effect.Always property computation):
    Effect.Always property (Effect.translate m computation) :=
  match computation with
    | Done x => holds
    | Call o rest => r => Effect.alwaysTranslate property m (rest (sigReply m o r)) (holds (sigReply m o r))

--| Widening a computation over closed abilities into the same abilities
--| followed by a row keeps `Always`: `widenIn` is the computation itself in
--| the empty row and `translate` in any other, and both keep it. This is the
--| shape of the term the elaborator produces for `{A}` code used in `{A | e}`.
theorem Effect.alwaysWidenIn ∀ [a: Type] (pre: Type → Type) (preRes: (t: Type) → (t → Type) → pre t → Type)
    (property: a → Prop) (row: Effects)
    (m: SigMap (pre NoOp) (preRes NoOp NoRes) (pre (rowOp row)) (preRes (rowOp row) (rowRes row)))
    (computation: Comp (pre NoOp) (preRes NoOp NoRes) a)
    (holds: Effect.Always property computation):
    Effect.Always property (Effect.widenIn pre preRes row m computation) :=
  match row with
    | Effects.Empty => holds
    | Effects.Ops _ _ => Effect.alwaysTranslate property m computation holds
