--| Lemmas about keys: finding by key ([`List.findKey`]), at most one element
--| having any key ([`List.occurrencesKeyDistinct`]), and keys that stay
--| distinct when the list is rearranged ([`List.distinctMapPerm`],
--| [`List.distinctPerm`]). `List.differenceBy` and `List.appendNewBy` are in
--| `List/ByKey.sw`; these lemmas are in a file of their own because they need
--| `List/Count.sw`, `List/Map.sw` and `List/Membership.sw`, which a program
--| using only those two functions shouldn't load.
-- (SW-363) They decide equality with `DecEq`, so aren't with `List.find` and
-- `List.Distinct` in the toolkit.

--| Finding by key: what is found has the key, and when some element has the
--| key, something is found.
theorem List.findKey ∀ [auto eq: DecEq k] (xs: List a) (key: a → k) (kk: k) (y: a)
    (h: List.find xs (x => key x == kk) = Some y):
    key y = kk :=
  match List.findSome xs (x => key x == kk) y h with | Both py m => py.read

theorem List.findKeySome ∀ [auto eq: DecEq k] (xs: List a) (key: a → k) (kk: k)
    (m: kk ∈ List.map xs key):
    List.find xs (x => key x == kk) ≠ None :=
  h =>
    List.anyElim (x => key x = kk) Void xs (List.memMapAny xs key kk m) (x inXs e =>
      List.findNoneNotMem xs (z => key z == kk) x ((DecEq.decide (key x) kk).complete e) inXs h)

--| No element of the rest has the key of the head that has `kk`, if the head's key isn't among theirs.
theorem List.occurrencesKeyAbsent ∀ [auto eq: DecEq k] (xs: List a) (key: a → k) (x: a) (kk: k)
    (notMem: key x ∉ List.map xs key)
    (t: (key x == kk) = True):
    List.occurrences xs (y => key y == kk) = 0 :=
  match n: List.occurrences xs (y => key y == kk) with
    | Zero => byComputing
    | Succ m =>
      let found: xs.any (y => key y == kk) := rewrite List.anyOccurrences xs (y => key y == kk), n
      let Witness y (Both inXs py) := found
      Void.impossible
        (notMem
          (Eq.subst (z => z ∈ List.map xs key) (Eq.trans py.read t.read.flipped) (List.memMapIntro xs y inXs key)))

--| Distinct keys: at most one element has any key.
theorem List.occurrencesKeyDistinct ∀ [auto eq: DecEq k] (xs: List a) (key: a → k) (kk: k)
    (h: List.Distinct (List.map xs key)):
    List.occurrences xs (x => key x == kk) ≤ 1 :=
  match xs, h with
    | [], d => byComputing
    | [x, ..xs], Both notMem d =>
      rewrite List.occurrencesCons xs x (y => key y == kk) then
        Bool.inspect
          (key x == kk)
          (c => Bool.toNat c + List.occurrences xs (y => key y == kk) ≤ 1)
          (t => rewrite List.occurrencesKeyAbsent xs key x kk notMem t)
          (f => List.occurrencesKeyDistinct xs key kk d)

--| If the head's key is the only one of its kind, it isn't among the keys of the rest.
theorem List.memMapOfOccurrences ∀ [auto eq: DecEq k] (xs: List a) (key: a → k) (x: a)
    (h: List.occurrences [x, ..xs] (z => key z == key x) ≤ 1):
    key x ∉ List.map xs key :=
  m =>
    List.anyElim (y => key y = key x) Void xs (List.memMapAny xs key (key x) m) (y inXs e =>
      match n: List.occurrences xs (z => key z == key x) with
        | Zero =>
          let none: xs.any (z => key z == key x) = False := rewrite n at List.anyOccurrences xs (z => key z == key x)
          (none.read y inXs).read e
        | Succ c =>
          let one: Succ (List.occurrences xs (z => key z == key x)) ≤ 1 :=
            Eq.trans
              (Eq.flipped
                (Eq.cong
                  (t => Nat.leq t 1)
                  (List.occurrencesConsTrue xs
                    (z => key z == key x)
                    x
                    ((DecEq.decide (key x) (key x)).complete byComputing))))
              h
          Bool.falseNotTrue
            (Eq.trans (byComputing: False = Nat.leq (Succ (Succ c)) 1) (Eq.subst (m => Succ m ≤ 1) n one)))

--| When at most one element has any key, the keys are distinct.
theorem List.distinctOfOccurrences ∀ [auto eq: DecEq k] (xs: List a) (key: a → k)
    (h: ∀ (kk: k) => List.occurrences xs (x => key x == kk) ≤ 1):
    List.Distinct (List.map xs key) :=
  match xs with
    | [] => Trivial
    | [x, ..xs] =>
      Both
        (List.memMapOfOccurrences xs key x (h (key x)))
        (List.distinctOfOccurrences xs key (kk =>
          Bool.toNatAddLeOne
            (key x == kk)
            (List.occurrences xs (z => key z == kk))
            (rewrite List.occurrencesCons xs x (z => key z == kk) at h kk)))

--| Rearranging a list keeps its keys distinct.
theorem List.distinctMapPerm ∀ [auto eq: DecEq k] (xs: List a) (key: a → k) (ys: List a)
    (h: List.Perm xs ys)
    (d: List.Distinct (List.map ys key)):
    List.Distinct (List.map xs key) :=
  List.distinctOfOccurrences xs key (kk =>
    Eq.trans (Eq.cong (n => Nat.leq n 1) (h (x => key x == kk))) (List.occurrencesKeyDistinct ys key kk d))

--| Rearranging a list keeps it free of repeats.
theorem List.distinctPerm ∀ [auto eq: DecEq a] (xs ys: List a)
    (same: List.Perm xs ys)
    (distinct: List.Distinct ys):
    List.Distinct xs :=
  rewrite <- List.mapId xs then List.distinctMapPerm xs (x => x) ys same (rewrite List.mapId ys then distinct)

--| Looking up a key other than the first entry's looks in the rest.
theorem List.lookupConsOther ∀ [auto eq: DecEq k] (first key: k) (value: v) (rest: List (k, v))
    (differs: (first == key) = False):
    [(first, value), ..rest].lookup key = rest.lookup key :=
  match e: first == key with | False => byComputing

--| Looking up the first entry's key finds its value.
theorem List.lookupConsSame ∀ [auto eq: DecEq k] (key: k) (value: v) (rest: List (k, v)):
    [(key, value), ..rest].lookup key = Some value :=
  rewrite DecEq.refl key

--| Looking a key up in two lists joined, where the first has no such key,
--| is looking it up in the second.
theorem List.lookupAppendNone ∀ [auto eq: DecEq k] (xs ys: List (k, v)) (key: k)
    (none: xs.lookup key = None):
    (xs ++ ys).lookup key = ys.lookup key :=
  match xs with
    | [] => byComputing
    | [(first, value), ..rest] =>
      match e: first == key with
        | False => List.lookupAppendNone rest ys key none
