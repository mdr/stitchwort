--| How long the pieces of a [`Bytes`] are: what a reader's loop cites to
--| show that it stops. A loop that steps with [`Bytes.uncons`],
--| [`Bytes.drop`] or [`Bytes.find`] recurses on a computed value, so it
--| says `decreasing bytes.length` and gives each call a proof that the rest
--| is shorter, from one of these: no fuel.
-- A file of its own, so that programs using `Bytes` don't check these
-- proofs.

--| No bytes have length 0.
theorem Bytes.lengthEmpty: Bytes.empty.length = 0 := byComputing

--| Dropping `count` bytes leaves that many fewer, or none.
theorem Bytes.lengthDrop ∀ (bytes: Bytes) (count: Nat): (bytes.drop count).length = bytes.length - count :=
  List.lengthDropSub bytes.toList count

--| Taking `count` bytes gives that many, or all there are.
theorem Bytes.lengthTake ∀ (bytes: Bytes) (count: Nat): (bytes.take count).length = Nat.min count bytes.length :=
  List.lengthTakeMin bytes.toList count

--| A taken piece is no longer than the bytes.
theorem Bytes.lengthTakeLe ∀ (bytes: Bytes) (count: Nat): (bytes.take count).length ≤ bytes.length :=
  List.lengthTakeLe bytes.toList count

--| A slice has `to - from` bytes, or as many as are left after `from`.
theorem Bytes.lengthSlice ∀ (bytes: Bytes) (from to: Nat):
    (bytes.slice from to).length = Nat.min (to - from) (bytes.length - from) :=
  rewrite <- Bytes.lengthDrop bytes from then Bytes.lengthTake (bytes.drop from) (to - from)

--| Joined bytes are as long as both together.
theorem Bytes.lengthAppend ∀ (a b: Bytes): (Bytes.append a b).length = a.length + b.length :=
  List.lengthAppend a.toList b.toList

--| The two pieces of a split are the bytes' length together.
theorem Bytes.lengthSplitAt ∀ (bytes: Bytes) (count: Nat):
    (bytes.splitAt count).fst.length + (bytes.splitAt count).snd.length = bytes.length :=
  arithmetic [
    Bytes.lengthDrop bytes count,
    Bytes.lengthTake bytes count,
    Nat.minLeRight count bytes.length,
    Nat.minLeLeft count bytes.length,
    Nat.leMin (Nat.min count bytes.length) count bytes.length
  ]

--| What `uncons` leaves is one shorter: the fact for `decreasing
--| bytes.length` in a loop that reads a byte at a time,
--| `loop rest [decreasing := Bytes.unconsLength bytes first rest found]`
--| under `match found: bytes.uncons with | Some (first, rest) => …`.
theorem Bytes.unconsLength ∀ (bytes: Bytes) (first: Byte) (rest: Bytes)
    (found: bytes.uncons = Some (first, rest)):
    rest.length < bytes.length :=
  match bytes, found with
    | { toList = [] }, found => Void.impossible (Option.noneNotSome (first, rest) found)
    | { toList = [byte, ..others] }, found =>
      let same: ({ toList = others }: Bytes) = rest := Pair.mkInjectiveSnd (Option.someInjective found)
      rewrite same.flipped then Nat.leRefl (Succ (List.length others))

--| What `uncons` leaves is exactly one shorter.
theorem Bytes.unconsLengthSucc ∀ (bytes: Bytes) (first: Byte) (rest: Bytes)
    (found: bytes.uncons = Some (first, rest)):
    bytes.length = rest.length + 1 :=
  match bytes, found with
    | { toList = [] }, found => Void.impossible (Option.noneNotSome (first, rest) found)
    | { toList = [byte, ..others] }, found =>
      let same: ({ toList = others }: Bytes) = rest := Pair.mkInjectiveSnd (Option.someInjective found)
      rewrite same.flipped then arithmetic

--| Bytes with a first byte aren't empty.
theorem Bytes.unconsNone ∀ (bytes: Bytes) (none: bytes.uncons = None): bytes.length = 0 := match bytes, none with
  | { toList = [] }, none => byComputing
  | { toList = [byte, ..others] }, none =>
    Void.impossible (Option.someNotNone (byte, ({ toList = others }: Bytes)) none)

--| Where [`Bytes.findIn`] finds `wanted` is at or after `at`, and `wanted`
--| fits in the bytes from there.
theorem Bytes.findInFits ∀ (wanted: List Byte) (at: Nat) (bytes: List Byte) (position: Nat)
    (found: Bytes.findIn wanted at bytes = Some position):
    at ≤ position ∧ position + List.length wanted ≤ at + List.length bytes :=
  match bytes, found with
    | [], found =>
      match wanted, found with
        | [], found => let same: at = position := Option.someInjective found; rewrite same.flipped then arithmetic
        | [byte, ..others], found => Void.impossible (Option.noneNotSome position found)
    | [first, ..rest], found =>
      match starts: List.startsWith [first, ..rest] wanted with
        | True =>
          let same: at = position := Option.someInjective found
          let fits := List.startsWithLength [first, ..rest] wanted starts
          rewrite same.flipped then arithmetic
        | False =>
          let (Both after within) := Bytes.findInFits wanted (at + 1) rest position found
          arithmetic

--| A found position is at or after `from`, and what was looked for fits in
--| the bytes from there: `position + wanted.length ≤ bytes.length`. So
--| after `bytes.find 0 separator` gives `Some position`, `bytes.drop
--| (position + separator.length)` is shorter than `bytes` whenever the
--| separator isn't empty.
theorem Bytes.findFits ∀ (bytes: Bytes) (from: Nat) (wanted: Bytes) (position: Nat)
    (found: bytes.find from wanted = Some position):
    from ≤ position ∧ position + wanted.length ≤ bytes.length :=
  match within: Nat.leq from bytes.length with
    | True =>
      let (Both after fits) := Bytes.findInFits wanted.toList from (List.drop bytes.toList from) position found
      arithmetic [List.lengthDropSub bytes.toList from]

--| What is left after a found, non-empty `wanted` is shorter: the fact for
--| `decreasing bytes.length` in a loop that cuts at a separator,
--| `loop (bytes.drop (position + separator.length)) [decreasing :=
--| Bytes.findDropLength bytes from separator position found some]`.
theorem Bytes.findDropLength ∀ (bytes: Bytes) (from: Nat) (wanted: Bytes) (position: Nat)
    (found: bytes.find from wanted = Some position)
    (some: 0 < wanted.length):
    (bytes.drop (position + wanted.length)).length < bytes.length :=
  arithmetic [Bytes.lengthDrop bytes (position + wanted.length), Bytes.findFits bytes from wanted position found]

--| Appending bytes is associative.
theorem Bytes.appendAssoc ∀ (a b c: Bytes): (a.append b).append c = a.append (b.append c) :=
  Bytes.toListInjective ((a.append b).append c) (a.append (b.append c)) (List.appendAssoc a.toList b.toList c.toList)

--| Appending no bytes changes nothing.
theorem Bytes.appendEmpty ∀ (a: Bytes): a.append Bytes.empty = a :=
  Bytes.toListInjective (a.append Bytes.empty) a (List.appendNil a.toList)
