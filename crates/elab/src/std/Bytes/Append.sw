--| What appending does to the other operations on [`Bytes`]: a reader that
--| is fed its input in pieces holds `seen.append more`, and these say what
--| of its work on `seen` still stands. A prefix, a `take` or a `drop`
--| inside the first part isn't changed by what comes after; a search that
--| succeeded in the first part still does; one that failed can go on from
--| near the first part's end and needn't start again.
-- A file of its own, so that programs using `Bytes` don't check these
-- proofs. The `List` lemmas here are the same facts about lists.

--| Appending to no bytes gives the bytes appended.
theorem Bytes.emptyAppend ∀ (a: Bytes): Bytes.empty.append a = a := byComputing

--| Joining pieces with one more at the end is joining them and appending
--| it.
theorem Bytes.concatListsSnoc ∀ (pieces: List Bytes) (last: Bytes):
    Bytes.concatLists (List.append pieces [last]) = List.append (Bytes.concatLists pieces) last.toList :=
  match pieces with
    | [] => List.appendNil last.toList
    | [piece, ..rest] =>
      rewrite Bytes.concatListsSnoc rest last then
        Eq.flipped (List.appendAssoc piece.toList (Bytes.concatLists rest) last.toList)

--| Joining pieces with one more at the end is joining them and appending
--| it.
theorem Bytes.concatSnoc ∀ (pieces: List Bytes) (last: Bytes):
    Bytes.concat (List.append pieces [last]) = (Bytes.concat pieces).append last :=
  Bytes.toListInjective
    (Bytes.concat (List.append pieces [last]))
    ((Bytes.concat pieces).append last)
    (Bytes.concatListsSnoc pieces last)

-- Lists

--| A list that starts with `prefix` still does with more after it.
theorem List.startsWithAppendMore ∀ [auto eq: DecEq a] (xs prefix more: List a)
    (starts: List.startsWith xs prefix = True):
    List.startsWith (List.append xs more) prefix = True :=
  match xs, prefix with
    | [], [] => cases
    | [x, ..rest], [] => byComputing
    | [x, ..rest], [p, ..ps] =>
      let Both same tail := starts
      rewrite same, List.startsWithAppendMore rest ps more tail

--| Whether a list starts with a `prefix` no longer than it doesn't depend
--| on what comes after the list.
theorem List.startsWithAppendLong ∀ [auto eq: DecEq a] (xs prefix more: List a)
    (fits: List.length prefix ≤ List.length xs):
    List.startsWith (List.append xs more) prefix = List.startsWith xs prefix :=
  match xs, prefix with
    | [], [] => cases
    | [x, ..rest], [] => byComputing
    | [x, ..rest], [p, ..ps] => rewrite List.startsWithAppendLong rest ps more (arithmetic)

--| Taking no more than the first list has takes nothing of the second.
theorem List.takeAppendWithin ∀ (xs ys: List a) (count: Nat)
    (within: count ≤ List.length xs):
    List.take (List.append xs ys) count = List.take xs count :=
  match count, xs with
    | Zero, _ => cases
    | Succ fewer, [x, ..rest] => Eq.cong (Cons x) (List.takeAppendWithin rest ys fewer (arithmetic))

--| Dropping no more than the first list has leaves all of the second.
theorem List.dropAppendWithin ∀ (xs ys: List a) (count: Nat)
    (within: count ≤ List.length xs):
    List.drop (List.append xs ys) count = List.append (List.drop xs count) ys :=
  match count, xs with
    | Zero, _ => cases
    | Succ fewer, [x, ..rest] => List.dropAppendWithin rest ys fewer (arithmetic)

--| Taking from a prefix is taking from the list, while the prefix is long
--| enough.
theorem List.takeTakeWithin ∀ (xs: List a) (count fewer: Nat)
    (within: fewer ≤ count):
    List.take (List.take xs count) fewer = List.take xs fewer :=
  match fewer, count, xs with
    | Zero, _, _ => cases
    | Succ less, Succ before, [] => byComputing
    | Succ less, Succ before, [x, ..rest] => Eq.cong (Cons x) (List.takeTakeWithin rest before less (arithmetic))

-- Searching

--| What [`Bytes.findIn`] found is still found, at the same place, with
--| more bytes after.
theorem Bytes.findInAppendFound ∀ (wanted: List Byte) (at: Nat) (bytes more: List Byte) (position: Nat)
    (found: Bytes.findIn wanted at bytes = Some position):
    Bytes.findIn wanted at (List.append bytes more) = Some position :=
  match bytes, found with
    | [], found =>
      match wanted, found with
        | [], found =>
          match more with
            | [] => found
            | [next, ..later] => found
        | [byte, ..others], found => Void.impossible (Option.noneNotSome position found)
    | [first, ..rest], found =>
      match starts: List.startsWith [first, ..rest] wanted with
        | True => rewrite List.startsWithAppendMore [first, ..rest] wanted more starts then found
        | False =>
          let (Both after within) := Bytes.findInFits wanted (at + 1) rest position found
          rewrite List.startsWithAppendLong [first, ..rest] wanted more (arithmetic), starts then
            Bytes.findInAppendFound wanted (at + 1) rest more position found

--| A search by [`Bytes.findIn`] that found nothing needn't be started
--| again when more bytes come: `skip` bytes can be passed over, all but the
--| last `wanted.length - 1` of those searched.
theorem Bytes.findInAppendSkipped ∀ (wanted: List Byte) (at: Nat) (bytes more: List Byte) (skip: Nat)
    (missing: Bytes.findIn wanted at bytes = None)
    (skipped: skip = List.length bytes + 1 - List.length wanted):
    Bytes.findIn wanted at (List.append bytes more)
      = Bytes.findIn wanted (skip + at) (List.drop (List.append bytes more) skip) :=
  match bytes, missing with
    | [], missing =>
      match wanted, missing with
        | [], missing => Void.impossible (Option.someNotNone at missing)
        | [byte, ..others], missing =>
          let none: skip = 0 := arithmetic
          rewrite none
    | [first, ..rest], missing =>
      match starts: List.startsWith [first, ..rest] wanted with
        | False =>
          match fits: Nat.leq (List.length wanted) (List.length rest + 1) with
            | True =>
              let fewer := List.length rest + 1 - List.length wanted
              let one: skip = Succ fewer := arithmetic
              let moved: fewer + (at + 1) = Succ (fewer + at) := arithmetic
              rewrite one, List.startsWithAppendLong [first, ..rest] wanted more fits, starts, <- moved then
                Bytes.findInAppendSkipped wanted (at + 1) rest more fewer missing byComputing
            | False =>
              let none: skip = 0 := arithmetic [Nat.leqFalse (List.length wanted) (List.length rest + 1) fits]
              rewrite none

-- Bytes

--| Bytes that start with `prefix` still do with more after them.
theorem Bytes.startsWithAppendMore ∀ (bytes prefix more: Bytes)
    (starts: bytes.startsWith prefix = True):
    (bytes.append more).startsWith prefix = True :=
  List.startsWithAppendMore bytes.toList prefix.toList more.toList starts

--| Whether bytes start with a `prefix` no longer than they are doesn't
--| depend on what comes after them.
theorem Bytes.startsWithAppendLong ∀ (bytes prefix more: Bytes)
    (fits: prefix.length ≤ bytes.length):
    (bytes.append more).startsWith prefix = bytes.startsWith prefix :=
  List.startsWithAppendLong bytes.toList prefix.toList more.toList fits

--| Taking no more than the first part has takes nothing of the second.
theorem Bytes.takeAppendWithin ∀ (bytes more: Bytes) (count: Nat)
    (within: count ≤ bytes.length):
    (bytes.append more).take count = bytes.take count :=
  Bytes.toListInjective
    ((bytes.append more).take count)
    (bytes.take count)
    (List.takeAppendWithin bytes.toList more.toList count within)

--| Dropping no more than the first part has leaves all of the second.
theorem Bytes.dropAppendWithin ∀ (bytes more: Bytes) (count: Nat)
    (within: count ≤ bytes.length):
    (bytes.append more).drop count = (bytes.drop count).append more :=
  Bytes.toListInjective
    ((bytes.append more).drop count)
    ((bytes.drop count).append more)
    (List.dropAppendWithin bytes.toList more.toList count within)

--| Taking the first part's length of a join gives the first part.
theorem Bytes.takeAppendLength ∀ (bytes more: Bytes): (bytes.append more).take bytes.length = bytes :=
  Bytes.toListInjective ((bytes.append more).take bytes.length) bytes (List.takeAppend bytes.toList more.toList)

--| Dropping the first part's length of a join leaves the second part.
theorem Bytes.dropAppendLength ∀ (bytes more: Bytes): (bytes.append more).drop bytes.length = more :=
  Bytes.toListInjective ((bytes.append more).drop bytes.length) more (List.dropAppend bytes.toList more.toList)

--| The first `count` bytes and the rest make the whole.
theorem Bytes.appendTakeDrop ∀ (bytes: Bytes) (count: Nat): (bytes.take count).append (bytes.drop count) = bytes :=
  Bytes.toListInjective ((bytes.take count).append (bytes.drop count)) bytes (List.appendTakeDrop bytes.toList count)

--| A search that succeeded still does, at the same place, with more bytes
--| after: a reader that has found its separator needn't look again when
--| more arrives.
theorem Bytes.findAppendFound ∀ (bytes more: Bytes) (from: Nat) (wanted: Bytes) (position: Nat)
    (found: bytes.find from wanted = Some position):
    (bytes.append more).find from wanted = Some position :=
  match within: Nat.leq from bytes.length with
    | True =>
      let longer: Nat.leq from (bytes.append more).length = True := arithmetic [Bytes.lengthAppend bytes more]
      rewrite longer, List.dropAppendWithin bytes.toList more.toList from within then
        Bytes.findInAppendFound wanted.toList from (List.drop bytes.toList from) more.toList position found

--| Nothing at all is found wherever the search starts.
theorem Bytes.findInNothing ∀ (at: Nat) (bytes: List Byte): Bytes.findIn [] at bytes = Some at := match bytes with
  | [] => byComputing
  | [first, ..rest] => byComputing

--| A search that failed can be resumed when more bytes come, without
--| starting again: anything found in the longer bytes begins in the last
--| `wanted.length - 1` of those already searched, or after them. So a
--| reader fed a byte at a time looks at each byte a fixed number of times.
theorem Bytes.findAppendResumed ∀ (bytes more: Bytes) (from: Nat) (wanted: Bytes)
    (missing: bytes.find from wanted = None):
    (bytes.append more).find from wanted
      = (bytes.append more).find (Nat.max from (bytes.length + 1 - wanted.length)) wanted :=
  match within: Nat.leq from bytes.length with
    | False =>
      let same: Nat.max from (bytes.length + 1 - wanted.length) = from :=
        arithmetic [Nat.leqFalse from bytes.length within]
      rewrite same
    | True =>
      match wanted, missing with
        | { toList = [] }, missing =>
          Void.impossible
            (Option.someNotNone from
              (Eq.trans (Eq.flipped (Bytes.findInNothing from (List.drop bytes.toList from))) missing))
        | { toList = [byte, ..others] }, missing =>
          let sought: List Byte := [byte, ..others]
          let skip := List.length (List.drop bytes.toList from) + 1 - List.length sought
          let resumed := Nat.max from (bytes.length + 1 - List.length sought)
          let landed: skip + from = resumed := arithmetic [List.lengthDropSub bytes.toList from]
          let longer: Nat.leq from (bytes.append more).length = True := arithmetic [Bytes.lengthAppend bytes more]
          let reached: Nat.leq resumed (bytes.append more).length = True := arithmetic [Bytes.lengthAppend bytes more]
          let dropped: List.drop (List.append bytes.toList more.toList) resumed
            = List.drop (List.append (List.drop bytes.toList from) more.toList) skip :=
            rewrite <- landed,
                Nat.addComm skip from,
                List.dropAdd from skip (List.append bytes.toList more.toList),
                List.dropAppendWithin bytes.toList more.toList from within
          rewrite longer, reached, dropped, <- landed, List.dropAppendWithin bytes.toList more.toList from within then
            Bytes.findInAppendSkipped sought from (List.drop bytes.toList from) more.toList skip missing byComputing

--| The first `count` bytes of a join: those of the first part, then as
--| many of the second as `count` still asks for.
theorem Bytes.takeAppend ∀ (bytes more: Bytes) (count: Nat):
    (bytes.append more).take count = (bytes.take count).append (more.take (count - (bytes.take count).length)) :=
  Bytes.toListInjective
    ((bytes.append more).take count)
    ((bytes.take count).append (more.take (count - (bytes.take count).length)))
    (Eq.flipped (List.takeAppendRest bytes.toList more.toList count))

--| Bytes of length 0 are the empty bytes.
theorem Bytes.emptyOfLength ∀ (bytes: Bytes) (none: bytes.length = 0): bytes = Bytes.empty := match bytes, none with
  | { toList = [] }, none => byComputing

--| Taking as many bytes as there are, or more, takes them all.
theorem Bytes.takeAll ∀ (bytes: Bytes) (count: Nat) (all: bytes.length ≤ count): bytes.take count = bytes :=
  Bytes.toListInjective (bytes.take count) bytes (List.takeAll bytes.toList count all)

--| Taking from a piece taken is taking from the whole, while the piece is
--| long enough.
theorem Bytes.takeTake ∀ (bytes: Bytes) (count fewer: Nat)
    (within: fewer ≤ count):
    (bytes.take count).take fewer = bytes.take fewer :=
  Bytes.toListInjective
    ((bytes.take count).take fewer)
    (bytes.take fewer)
    (List.takeTakeWithin bytes.toList count fewer within)

--| [`Bytes.findAppendResumed`] for bytes all there: when nothing was
--| found in the first `searched` of them, the search of them all can start
--| `wanted.length - 1` before the end of those.
theorem Bytes.findTakeResumed ∀ (bytes: Bytes) (searched from: Nat) (wanted: Bytes)
    (within: searched ≤ bytes.length)
    (missing: (bytes.take searched).find from wanted = None):
    bytes.find from wanted = bytes.find (Nat.max from (searched + 1 - wanted.length)) wanted :=
  let taken: (bytes.take searched).length = searched := arithmetic [Bytes.lengthTake bytes searched]
  let resumed := Bytes.findAppendResumed (bytes.take searched) (bytes.drop searched) from wanted missing
  rewrite Bytes.appendTakeDrop bytes searched, taken at resumed then resumed
