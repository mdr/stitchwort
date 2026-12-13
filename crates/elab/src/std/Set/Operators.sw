--| `∪` and `∩`: the interfaces `Union` and `Intersect`, with the laws that
--| make a union and an intersection what they say, and `Set`'s instances,
--| so `a ∪ b` on two sets is `Set.union a b` and `a ∩ b` is
--| `Set.intersect a b`. A project's own set-like type gets the operators
--| with an instance of each.
-- (docs/proposals/set-operators.md §3 C; D3931)

--| A union: `a ∪ b` is `Union.union a b`. The order and grouping of a union
--| don't matter, and a thing joined with itself is itself. `Map` has no
--| instance (`Map.union` keeps the first map's value where both have a key,
--| so it doesn't commute), and neither has `List` (`xs ++ ys` isn't
--| `ys ++ xs`).
interface Union (s: Type) = {
  union: s → s → s,
  unionAssoc: ∀ (a b c: s) => union (union a b) c = union a (union b c),
  unionComm: ∀ (a b: s) => union a b = union b a,
  unionSelf: ∀ (a: s) => union a a = a
}

--| An intersection, over a union: `a ∩ b` is `Intersect.intersect a b`. Its
--| order and grouping don't matter, and the two operations undo each
--| other's additions: `a ∪ (a ∩ b)` and `a ∩ (a ∪ b)` are both `a`.
interface Intersect (s: Type) = {
  union: Union s,
  intersect: s → s → s,
  intersectAssoc: ∀ (a b c: s) => intersect (intersect a b) c = intersect a (intersect b c),
  intersectComm: ∀ (a b: s) => intersect a b = intersect b a,
  unionAbsorbs: ∀ (a b: s) => Union.union a (intersect a b) = a,
  intersectAbsorbs: ∀ (a b: s) => intersect a (Union.union a b) = a
}

--| Grouping a union of sets differently gives the same set.
@[allow "set-operator"] -- the instance's own law fields: `∪` and `∩` on a set are defined by these, so the proofs can't use them
theorem Set.unionAssoc ∀ (a b c: Set k [ord := o]): Set.union (Set.union a b) c = Set.union a (Set.union b c) :=
  Set.ext (Set.union (Set.union a b) c) (Set.union a (Set.union b c)) (key =>
    rewrite Set.containsUnion (Set.union a b) key c,
        Set.containsUnion a key b,
        Set.containsUnion a key (Set.union b c),
        Set.containsUnion b key c then
      Bool.orAssoc (key ∈ a) (key ∈ b) (key ∈ c))

--| The union of two sets in either order is the same set.
@[allow "set-operator"] -- the instance's own law fields: `∪` and `∩` on a set are defined by these, so the proofs can't use them
theorem Set.unionComm ∀ (a b: Set k [ord := o]): Set.union a b = Set.union b a :=
  Set.ext (Set.union a b) (Set.union b a) (key =>
    rewrite Set.containsUnion a key b, Set.containsUnion b key a then Bool.orComm (key ∈ a) (key ∈ b))

--| The union of a set with itself is the set.
@[allow "set-operator"] -- the instance's own law fields: `∪` and `∩` on a set are defined by these, so the proofs can't use them
theorem Set.unionSelf ∀ (a: Set k [ord := o]): Set.union a a = a :=
  Set.ext (Set.union a a) a (key => rewrite Set.containsUnion a key a then Bool.orSelf (key ∈ a))

--| Grouping an intersection of sets differently gives the same set.
@[allow "set-operator"] -- the instance's own law fields: `∪` and `∩` on a set are defined by these, so the proofs can't use them
theorem Set.intersectAssoc ∀ (a b c: Set k [ord := o]):
    Set.intersect (Set.intersect a b) c = Set.intersect a (Set.intersect b c) :=
  Set.ext (Set.intersect (Set.intersect a b) c) (Set.intersect a (Set.intersect b c)) (key =>
    rewrite Set.containsIntersect (Set.intersect a b) key c,
        Set.containsIntersect a key b,
        Set.containsIntersect a key (Set.intersect b c),
        Set.containsIntersect b key c then
      Bool.andAssoc (key ∈ a) (key ∈ b) (key ∈ c))

--| The intersection of two sets in either order is the same set.
@[allow "set-operator"] -- the instance's own law fields: `∪` and `∩` on a set are defined by these, so the proofs can't use them
theorem Set.intersectComm ∀ (a b: Set k [ord := o]): Set.intersect a b = Set.intersect b a :=
  Set.ext (Set.intersect a b) (Set.intersect b a) (key =>
    rewrite Set.containsIntersect a key b, Set.containsIntersect b key a then Bool.andComm (key ∈ a) (key ∈ b))

--| Adding to `a` the keys it shares with `b` adds nothing.
@[allow "set-operator"] -- the instance's own law fields: `∪` and `∩` on a set are defined by these, so the proofs can't use them
theorem Set.unionAbsorbs ∀ (a b: Set k [ord := o]): Set.union a (Set.intersect a b) = a :=
  Set.ext (Set.union a (Set.intersect a b)) a (key =>
    rewrite Set.containsUnion a key (Set.intersect a b), Set.containsIntersect a key b then
      Bool.orAndSelf (key ∈ a) (key ∈ b))

--| Keeping the keys of `a` that are in `a ∪ b` keeps all of `a`.
@[allow "set-operator"] -- the instance's own law fields: `∪` and `∩` on a set are defined by these, so the proofs can't use them
theorem Set.intersectAbsorbs ∀ (a b: Set k [ord := o]): Set.intersect a (Set.union a b) = a :=
  Set.ext (Set.intersect a (Set.union a b)) a (key =>
    rewrite Set.containsIntersect a key (Set.union a b), Set.containsUnion a key b then
      Bool.andOrSelf (key ∈ a) (key ∈ b))

--| `a ∪ b` on sets is `Set.union a b`.
instance Set.instUnion: Union (Set k [ord := o]) :=
  { union = Set.union, unionAssoc = Set.unionAssoc, unionComm = Set.unionComm, unionSelf = Set.unionSelf }

--| `a ∩ b` on sets is `Set.intersect a b`.
instance Set.instIntersect: Intersect (Set k [ord := o]) := {
  union = Set.instUnion,
  intersect = Set.intersect,
  intersectAssoc = Set.intersectAssoc,
  intersectComm = Set.intersectComm,
  unionAbsorbs = Set.unionAbsorbs,
  intersectAbsorbs = Set.intersectAbsorbs
}

--| A union holds exactly what either set holds, written with `∪`.
theorem Set.memUnion ∀ (a b: Set k [ord := o]) (key: k): (key ∈ a ∪ b) ↔ ((key ∈ a) ∨ (key ∈ b)) :=
  Set.containsUnionIff a key b

--| An intersection holds exactly what both sets hold, written with `∩`.
theorem Set.memIntersect ∀ (a b: Set k [ord := o]) (key: k): (key ∈ a ∩ b) ↔ ((key ∈ a) ∧ (key ∈ b)) :=
  Set.containsIntersectIff a key b

--| Every set is a subset of itself.
theorem Set.subsetRefl ∀ (a: Set k [ord := o]): a ⊆ a := key held => held

--| A subset of a subset is a subset.
theorem Set.subsetTrans ∀ (a b c: Set k [ord := o]) (ab: a ⊆ b) (bc: b ⊆ c): a ⊆ c := key held => bc key (ab key held)

--| Sets that are subsets of each other are equal.
theorem Set.subsetAntisymm ∀ (a b: Set k [ord := o]) (ab: a ⊆ b) (ba: b ⊆ a): a = b :=
  Set.extIff a b (key => { forward = ab key, backward = ba key })

--| A set is a subset of its union with any set.
theorem Set.subsetUnionLeft ∀ (a b: Set k [ord := o]): a ⊆ a ∪ b := key held =>
  (Set.memUnion a b key).backward (Inl held)

--| A set is a subset of any union it is the right side of.
theorem Set.subsetUnionRight ∀ (a b: Set k [ord := o]): b ⊆ a ∪ b := key held =>
  (Set.memUnion a b key).backward (Inr held)

--| An intersection is a subset of its left set.
theorem Set.intersectSubsetLeft ∀ (a b: Set k [ord := o]): a ∩ b ⊆ a := key held =>
  ((Set.memIntersect a b key).forward held).left

--| An intersection is a subset of its right set.
theorem Set.intersectSubsetRight ∀ (a b: Set k [ord := o]): a ∩ b ⊆ b := key held =>
  ((Set.memIntersect a b key).forward held).right

--| A union is inside a set when both sides are.
theorem Set.unionSubset ∀ (a b c: Set k [ord := o]) (ac: a ⊆ c) (bc: b ⊆ c): a ∪ b ⊆ c := key held =>
  match (Set.memUnion a b key).forward held with
    | Inl inA => ac key inA
    | Inr inB => bc key inB

--| A set inside both sets is inside their intersection.
theorem Set.subsetIntersect ∀ (a b c: Set k [ord := o]) (ca: c ⊆ a) (cb: c ⊆ b): c ⊆ a ∩ b := key held =>
  (Set.memIntersect a b key).backward (Both (ca key held) (cb key held))

--| `a` is inside `b` exactly when joining them gives `b`.
theorem Set.subsetIffUnion ∀ (a b: Set k [ord := o]): (a ⊆ b) ↔ (a ∪ b = b) := {
  forward = ab => Set.subsetAntisymm (a ∪ b) b (Set.unionSubset a b b ab (Set.subsetRefl b)) (Set.subsetUnionRight a b),
  backward = eq => key held => rewrite eq at (Set.subsetUnionLeft a b key held)
}

--| `a` is inside `b` exactly when their intersection is `a`.
theorem Set.subsetIffIntersect ∀ (a b: Set k [ord := o]): (a ⊆ b) ↔ (a ∩ b = a) := {
  forward = ab =>
    Set.subsetAntisymm (a ∩ b) a (Set.intersectSubsetLeft a b) (Set.subsetIntersect a b a (Set.subsetRefl a) ab),
  backward = eq => key held => Set.intersectSubsetRight a b key (rewrite eq.flipped at held)
}

--| A union's left element can be moved past another: `a ∪ (b ∪ c)` is `b ∪ (a ∪ c)`, for any `Union`.
theorem Union.unionLeftComm ∀ [auto u: Union s] (a b c: s):
    Union.union a (Union.union b c) = Union.union b (Union.union a c) :=
  calc Union.union a (Union.union b c)
    _ = Union.union (Union.union a b) c := (Union.unionAssoc a b c).flipped
    _ = Union.union (Union.union b a) c := Eq.cong (x => Union.union x c) (Union.unionComm a b)
    _ = Union.union b (Union.union a c) := Union.unionAssoc b a c

--| An intersection of a thing with itself is itself, for any `Intersect`.
theorem Intersect.intersectSelf ∀ [auto i: Intersect s] (a: s): Intersect.intersect a a = a :=
  Eq.trans (Eq.cong (x => Intersect.intersect a x) (Union.unionSelf a).flipped) (Intersect.intersectAbsorbs a a)

test "set: union and intersect through the interfaces" :=
  Union.union (Set.fromList [1, 2]) (Set.fromList [2, 3]) == Set.fromList [1, 2, 3]
    ∧ Intersect.intersect (Set.fromList [1, 2]) (Set.fromList [2, 3]) == Set.fromList [2]
