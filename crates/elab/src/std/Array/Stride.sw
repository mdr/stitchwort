--| `Array.everyNth`: every `step`-th element of an array from an index, read
--| straight from the buffer, so O(the number kept) when run rather than O(the
--| size). Its own file, so arrays that don't stride don't load the stepped
--| range's facts.

--| The elements of `array` at `indexes`, in order, each read in constant time
--| by `getLt`: `ok` says that every index is in range. One pass over `indexes`.
def Array.readLt (array: Array a): (indexes: List Nat) → (ok: ∀ (i ∈ indexes) => i < array.size) → List a
  | [], _ => []
  | [i, ..rest], ok => [array.getLt i [ok := ok i (Inl byComputing)], ..array.readLt rest (j h => ok j (Inr h))]

--| Every `step`-th element, starting at index `from`: `[0, 1, 2, 3, 4, 5, 6].toArray.everyNth 3
--| (from := 1)` is `[1, 4].toArray`. The indexes are `List.stepRange from array.size step`, each
--| read in constant time (the proof that it is in range is the index's membership in that
--| range, which `arithmetic` reads as its bounds), so no element in between is touched: O(the
--| number kept), not O(the size). Step 0 gives just the element at `from`; an index past the end
--| gives the empty array. To proofs it is the list's `everyNth` ([`Array.everyNthToList`]).
def Array.everyNth (array: Array a) (step: Nat) (from: Nat := 0): Array a :=
  { toList = array.readLt (List.stepRange from array.size step) (i h => arithmetic) }

test "Array.everyNth" :=
  [0, 1, 2, 3, 4, 5, 6].toArray.everyNth 3 == [0, 3, 6].toArray
    ∧ [0, 1, 2, 3, 4, 5, 6].toArray.everyNth 3 (from := 1) == [1, 4].toArray
    ∧ [0, 1, 2, 3, 4].toArray.everyNth 2 (from := 1) == [1, 3].toArray

test "Array.everyNth, a step that doesn't divide, step 0, offset past the end" :=
  [0, 1, 2, 3, 4].toArray.everyNth 4 == [0, 4].toArray
    ∧ [0, 1, 2, 3, 4].toArray.everyNth 0 (from := 2) == [2].toArray
    ∧ [0, 1, 2].toArray.everyNth 2 (from := 3) == Array.empty
    ∧ (Array.empty: Array Nat).everyNth 1 == Array.empty

--| `Array.readLt` has one element per index.
theorem Array.lengthReadLt ∀ (array: Array a) (indexes: List Nat)
    (ok: ∀ (i ∈ indexes) => i < array.size):
    List.length (array.readLt indexes ok) = List.length indexes :=
  match indexes with
    | [] => byComputing
    | [i, ..rest] => Eq.cong Succ (Array.lengthReadLt array rest (j h => ok j (Inr h)))

--| Index `k` of `Array.readLt` is what `array.get` finds at index `k` of `indexes`.
theorem Array.getReadLt ∀ (array: Array a) (indexes: List Nat)
    (ok: ∀ (i ∈ indexes) => i < array.size) (k: Nat):
    List.get (array.readLt indexes ok) k = (List.get indexes k).flatMap array.get :=
  match indexes, k with
    | [], _ => byComputing
    | [i, ..rest], Zero => (Array.getLtGet array i (ok i (Inl byComputing))).flipped
    | [i, ..rest], Succ k => Array.getReadLt array rest (j h => ok j (Inr h)) k

--| Step 0 keeps the element at `from`, if there is one.
theorem Array.everyNthToListZero ∀ (array: Array a) (r: Nat):
    (array.everyNth 0 (from := r)).toList = array.toList.everyNth 0 (from := r) :=
  List.extGet _ _ (i =>
    calc List.get (array.everyNth 0 (from := r)).toList i
      _ = (List.get (List.stepRange r array.size 0) i).flatMap array.get :=
        Array.getReadLt array (List.stepRange r array.size 0) (j h => arithmetic) i
      _ = List.get (array.get r).toList i :=
        if h: r < array.size then
          calc (List.get (List.stepRange r array.size 0) i).flatMap array.get
            _ = (List.get [r] i).flatMap array.get :=
              Eq.cong (t => (List.get t i).flatMap array.get) (List.stepRangeZero r array.size h)
            _ = List.get (array.get r).toList i := match i, array.get r with
              | Zero, None => byComputing
              | Zero, Some x => byComputing
              | Succ j, None => byComputing
              | Succ j, Some x => byComputing
        else
          calc (List.get (List.stepRange r array.size 0) i).flatMap array.get
            _ = (List.get ([]: List Nat) i).flatMap array.get :=
              Eq.cong (t => (List.get t i).flatMap array.get) (List.stepRangeZeroEmpty r array.size arithmetic)
            _ = List.get (array.get r).toList i :=
              rewrite Array.getPast array r arithmetic then
                match i with
                  | Zero => byComputing
                  | Succ j => byComputing
      _ = List.get (array.toList.everyNth 0 (from := r)) i :=
        Eq.cong (t => List.get t i) (Eq.flipped (List.everyNthZero array.toList r)))

--| `array.everyNth p (from := r)` has the same elements as the list `array.toList.everyNth p (from := r)`,
--| so every fact about the list's `everyNth` ([`List.everyNthIndex`], [`List.everyNthRange`]) is one
--| about the array's. Proved by index: the array reads index `r + i * p` for `i` below the count of
--| steps, and past the count both sides are `None`; step 0 is [`Array.everyNthToListZero`].
theorem Array.everyNthToList ∀ (array: Array a) (p r: Nat):
    (array.everyNth p (from := r)).toList = array.toList.everyNth p (from := r) :=
  match p with
    | Zero => Array.everyNthToListZero array r
    | Succ k => List.extGet _ _ (i =>
      calc List.get (array.everyNth (Succ k) (from := r)).toList i
        _ = (List.get (List.stepRange r array.size (Succ k)) i).flatMap array.get :=
          Array.getReadLt array (List.stepRange r array.size (Succ k)) (j h => arithmetic) i
        _ = List.get (array.toList.everyNth (Succ k) (from := r)) i :=
          let step := Succ k
          let index := List.everyNthIndex array.toList step r i
          if h: i < List.stepCount (array.size - r) step then
            calc (List.get (List.stepRange r array.size step) i).flatMap array.get
              _ = (Some (r + i * step)).flatMap array.get :=
                Eq.cong
                  (t => t.flatMap array.get)
                  (List.getStepRange r array.size step i (rewrite List.lengthStepRange r array.size step then h))
              _ = List.get array.toList (r + i * step) := byComputing
              _ = List.get (array.toList.everyNth step (from := r)) i := index.flipped
          else
            let past: List.length (List.stepRange r array.size step) ≤ i :=
              rewrite List.lengthStepRange r array.size step then arithmetic
            let covered: array.size - r ≤ i * step :=
              Nat.leMulOfCeilDivLe (array.size - r) i step (arithmetic: Nat.ceilDiv (array.size - r) step ≤ i)
            calc (List.get (List.stepRange r array.size step) i).flatMap array.get
              _ = (None: Option Nat).flatMap array.get :=
                Eq.cong (t => t.flatMap array.get) (List.getPast (List.stepRange r array.size step) i past)
              _ = List.get array.toList (r + i * step) := (List.getPast array.toList (r + i * step) arithmetic).flipped
              _ = List.get (array.toList.everyNth step (from := r)) i := index.flipped)
