--| Lemmas about [`List.lookup`]: what it gives at the head, past another
--| key, for an absent key, and after a change to the values.
-- A file of its own, so that a program that only calls `lookup` doesn't
-- check these proofs.

--| The first entry's value is found by its key.
theorem List.lookupHead ∀ [auto eq: DecEq k] (key: k) (value: v) (rest: List (Pair k v)):
    List.lookup [(key, value), ..rest] key = Some value :=
  DecEq.reflDecide key (Some value) (rest.lookup key)

--| An entry with another key is passed over.
theorem List.lookupSkip ∀ [auto eq: DecEq k] (other key: k) (value: v) (rest: List (Pair k v))
    (differs: other ≠ key):
    List.lookup [(other, value), ..rest] key = rest.lookup key :=
  DecEq.ifNe differs (Some value) (rest.lookup key)

--| A key that no entry has is not found.
theorem List.lookupNone ∀ [auto eq: DecEq k] (entries: List (Pair k v)) (key: k)
    (absent: key ∉ entries.map (.fst)):
    entries.lookup key = None :=
  match entries, absent with
    | [], _ => byComputing
    | [MkPair other value, ..rest], absent =>
      rewrite List.lookupSkip other key value rest (same => absent (Inl same)) then
        List.lookupNone rest key (later => absent (Inr later))

--| What is found is an entry of the list, with the key.
theorem List.lookupSome ∀ [auto eq: DecEq k] (entries: List (Pair k v)) (key: k) (value: v)
    (found: entries.lookup key = Some value):
    (key, value) ∈ entries :=
  match entries, found with
    | [], found => Void.impossible (Option.noneNotSome value found)
    | [MkPair other first, ..rest], found =>
      match DecEq.split other key with
        | Inl same =>
          let here := rewrite same at found then rewrite List.lookupHead key first rest at found then found
          Inl (rewrite same, Option.someInjective here)
        | Inr differs =>
          let later := rewrite List.lookupSkip other key first rest differs at found then found
          Inr (List.lookupSome rest key value later)

--| Changing every value and then looking up is looking up and then
--| changing what was found: the keys, and so which entry is found, are the
--| same.
theorem List.lookupMapValues ∀ [auto eq: DecEq k] (entries: List (Pair k v)) (f: v → w) (key: k):
    List.lookup (entries.map (entry => (entry.fst, f entry.snd))) key = (entries.lookup key).map f :=
  match entries with
    | [] => byComputing
    | [MkPair other value, ..rest] =>
      match DecEq.split other key with
        | Inl same =>
          rewrite same,
              List.lookupHead key (f value) (rest.map (entry => (entry.fst, f entry.snd))),
              List.lookupHead key value rest
        | Inr differs =>
          rewrite List.lookupSkip other key (f value) (rest.map (entry => (entry.fst, f entry.snd))) differs,
              List.lookupSkip other key value rest differs then
            List.lookupMapValues rest f key

--| Entries in front that don't have the key are passed over.
theorem List.lookupAppendAbsent ∀ [auto eq: DecEq k] (front rest: List (Pair k v)) (key: k)
    (absent: key ∉ front.map (.fst)):
    List.lookup (List.append front rest) key = rest.lookup key :=
  match front, absent with
    | [], _ => byComputing
    | [MkPair other value, ..front], absent =>
      rewrite List.lookupSkip other key value (List.append front rest) (same => absent (Inl same)) then
        List.lookupAppendAbsent front rest key (later => absent (Inr later))
