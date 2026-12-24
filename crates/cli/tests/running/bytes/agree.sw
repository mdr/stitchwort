-- Every `Bytes` native against its definition (std/Bytes/Bytes.sw). Each
-- check compares what an operation gives on a `Bytes` with the same
-- operation worked out on the plain list of numbers, so a runner with
-- natives compares them with the definitions, and the reference evaluator,
-- which has none, says what the answers are.
namespace BytesAgree

import Std (Bytes, Byte, Char, List, Nat, Option, Text)

--| `count` numbers under 256, about half of them above 127.
def sample (seed: Nat): (count: Nat) → List Nat
  | 0 => []
  | Succ count => [seed / 65536 % 256, ..sample ((seed * 1103515245 + 12345) % 2147483648) count]

def sliceSpec (xs: List Nat) (from to: Nat): List Nat := xs.drop from |> .take (to - from)

def findFrom (wanted: List Nat): (at: Nat) → (xs: List Nat) → Option Nat
  | at, [] => if wanted.isEmpty then Some at else None
  | at, [x, ..rest] => if List.startsWith [x, ..rest] wanted then Some at else findFrom wanted (at + 1) rest

def findSpec (xs: List Nat) (from: Nat) (wanted: List Nat): Option Nat :=
  if from ≤ xs.length then findFrom wanted from (xs.drop from) else None

def toTextSpec (xs: List Nat): Option Text := Option.map (Bytes.decodeUtf8 xs) Text.fromList

def unconsAgrees (bytes: Bytes) (xs: List Nat): Bool := match bytes.uncons with
  | Some (first, rest) => [first.value, ..rest.toNats] == xs
  | None => xs.isEmpty

--| Each group of checks on the bytes of `xs`, with whether all of it held.
def groups (xs: List Nat): List (Text, Bool) :=
  let b := Bytes.fromNats xs
  let n := xs.length
  let positions := 0 ..< n + 3
  def pieces (check: Bytes → List Nat → Bool): Bool :=
    positions.all (from => positions.all (to => check (b.slice from to) (sliceSpec xs from to)))
  [
    ("list", b.toNats == xs ∧ b.length == n ∧ b.isEmpty == xs.isEmpty ∧ Bytes.fromList b.toList == b),
    ("get", positions.all (i => Option.map (b.get i) (.value) == xs.get i)),
    ("take", positions.all (i => (b.take i).toNats == xs.take i)),
    ("drop", positions.all (i => (b.drop i).toNats == xs.drop i)),
    ("splitAt", positions.all (i => (b.splitAt i).fst.toNats == xs.take i ∧ (b.splitAt i).snd.toNats == xs.drop i)),
    ("slice", pieces (piece spec => piece.toNats == spec ∧ piece.length == spec.length)),
    (
      "slice of a slice",
      pieces (piece spec =>
        (piece.slice 1 4).toNats == sliceSpec spec 1 4
          ∧ (piece.drop 2).toNats == spec.drop 2
          ∧ (piece.take 3 |> .drop 1).toNats == (spec.take 3 |> .drop 1)
          ∧ Option.map (piece.get 1) (.value) == spec.get 1
          ∧ (piece.slice 2 99 |> .slice 0 1).toNats == (sliceSpec spec 2 99 |> .take 1))
    ),
    ("uncons", pieces unconsAgrees),
    (
      "span",
      pieces (piece spec =>
        let cut := piece.span (byte => byte.value < 128)
        cut.fst.toNats == (spec.span (x => x < 128)).fst ∧ cut.snd.toNats == (spec.span (x => x < 128)).snd)
    ),
    (
      "append",
      positions.all (i =>
        Bytes.append (b.take i) (b.drop i) == b
          ∧ (Bytes.append (b.drop i) b).toNats == List.append (xs.drop i) xs
          ∧ (Bytes.append (b.take i) (b.slice 1 i)).toNats == List.append (xs.take i) (sliceSpec xs 1 i))
    ),
    (
      "concat",
      pieces (piece spec =>
        (Bytes.concat [b.slice 0 5, piece, Bytes.empty, b.slice 3 8, piece, b.slice 2 2]).toNats
          == List.concat [sliceSpec xs 0 5, spec, sliceSpec xs 3 8, spec])
        ∧ (Bytes.concat []).isEmpty
        ∧ Bytes.concat [b] == b
    ),
    (
      "startsWith",
      pieces (piece spec =>
        b.startsWith piece == List.startsWith xs spec ∧ piece.startsWith b == List.startsWith spec xs)
    ),
    (
      "find",
      positions.all (from =>
        positions.all (i =>
          (0 ..< 4).all (length =>
            b.find from (b.slice i (i + length)) == findSpec xs from (sliceSpec xs i (i + length))
              ∧ (b.drop 1).find from (b.slice i (i + length))
                == findSpec (xs.drop 1) from (sliceSpec xs i (i + length)))))
    ),
    (
      "equality",
      pieces (piece spec =>
        piece == Bytes.fromNats spec
          ∧ (piece == b) == (spec == xs)
          ∧ (piece == b.take 2) == (spec == xs.take 2)
          ∧ (piece != Bytes.fromNats [..spec, 0]))
    ),
    ("toText", pieces (piece spec => piece.toText == toTextSpec spec)),
    ("toTextLossy", pieces (piece spec => piece.toTextLossy.toList == Bytes.decodeLossy spec.length spec))
  ]

def report (name: Text) (results: List (Text, Bool)): {IO} () :=
  let failed := results.filter (result => !result.snd) |> .map (.fst)
  if failed.isEmpty then IO.print "${name}: ${results.length} groups agree"
  else IO.print "${name}: DISAGREE in ${failed.joinWith ", "}"

def utf8Spec (chars: List Char): List Nat := chars.concatMap Char.utf8

--| A text's UTF-8 and back, whole and for pieces of the text, whose
--| characters start partway into its buffer.
def textGroups (text: Text): List (Text, Bool) :=
  let positions := 0 ..< text.length + 2
  [
    ("utf8", text.utf8.toNats == utf8Spec text.toList ∧ text.utf8.length == text.utf8Length),
    ("back", text.utf8.toText == Some text),
    (
      "pieces",
      positions.all (from =>
        positions.all (to =>
          (text.slice from to).utf8.toNats == utf8Spec (text.slice from to).toList
            ∧ (text.slice from to).utf8.toText == Some (text.slice from to)))
    ),
    (
      "cut anywhere",
      (0 ..< text.utf8.length + 2).all (i => (text.utf8.take i).toText == toTextSpec (text.utf8.toNats.take i))
    ),
    (
      "lossy, cut anywhere at both ends",
      text.utf8.toTextLossy == text
        ∧ (0 ..< text.utf8.length + 2).all (from =>
          (0 ..< text.utf8.length + 2).all (to =>
            (text.utf8.slice from to).toTextLossy.toList
              == Bytes.decodeLossy (to - from) (sliceSpec text.utf8.toNats from to)))
    )
  ]

def shown (bytes: List Nat): Text := match (Bytes.fromNats bytes).toText with
  | Some text => "${bytes} is ${text.toList.map (.toNat)}"
  | None => "${bytes} is not UTF-8"

--| A buffer long enough that a short piece of it is copied and a long one
--| shares it.
def long: {IO} () :=
  let xs := sample 7 1100
  let b := Bytes.fromNats xs
  let most := b.slice 100 1000
  report "long" [
    ("short piece", (b.slice 5 20).toNats == sliceSpec xs 5 20 ∧ (b.slice 1090 2000).toNats == sliceSpec xs 1090 2000),
    ("long piece", most.toNats == sliceSpec xs 100 1000 ∧ most.length == 900),
    (
      "pieces of pieces",
      (most.slice 3 10).toNats == sliceSpec xs 103 110
        ∧ (most.slice 50 700 |> .slice 600 9999).toNats == sliceSpec xs 750 800
        ∧ (most.drop 899).toNats == sliceSpec xs 999 1000
        ∧ (most.take 40 |> .drop 7).toNats == sliceSpec xs 107 140
    ),
    (
      "ends",
      Option.map (b.get 1099) (.value) == xs.get 1099
        ∧ b.get 1100 == None
        ∧ (b.drop 1100).isEmpty
        ∧ (b.drop 5000).isEmpty
    ),
    (
      "find",
      b.find 0 (b.slice 1000 1003) == findSpec xs 0 (sliceSpec xs 1000 1003)
        ∧ most.find 10 (b.slice 990 1010) == None
        ∧ most.find 10 (b.slice 990 1000) == Some 890
    ),
    (
      "concat",
      (Bytes.concat [b.slice 1090 1100, most, b.slice 0 10]).toNats
        == List.concat [sliceSpec xs 1090 1100, sliceSpec xs 100 1000, sliceSpec xs 0 10]
    ),
    ("equality", most == Bytes.fromNats (sliceSpec xs 100 1000) ∧ most != b.slice 101 1001)
  ]

def main(): {IO} () :=
  report "empty" (groups [])
  report "one byte" (groups [255])
  report "random" (groups (sample 1 12))
  report "repeats" (groups [97, 98, 97, 98, 97, 98, 99, 13, 10, 13, 10, 255, 255])
  report "text bytes" (groups "aé€𝄞z".utf8.toNats)
  report "empty text" (textGroups "")
  report "plain text" (textGroups "plain text")
  report "mixed text" (textGroups "héllo €𝄞 z")
  report "edge characters" (textGroups "\u{7F}\u{80}\u{7FF}\u{800}\u{D7FF}\u{E000}\u{FFFF}\u{10000}\u{10FFFF}")
  long
  IO.print (shown [104, 105])
  IO.print (shown [194, 128])
  IO.print (shown [223, 191])
  IO.print (shown [224, 160, 128])
  IO.print (shown [237, 159, 191])
  IO.print (shown [238, 128, 128])
  IO.print (shown [240, 144, 128, 128])
  IO.print (shown [244, 143, 191, 191])
  IO.print (shown [192, 128])
  IO.print (shown [193, 191])
  IO.print (shown [224, 159, 191])
  IO.print (shown [237, 160, 128])
  IO.print (shown [240, 143, 191, 191])
  IO.print (shown [244, 144, 128, 128])
  IO.print (shown [245, 128, 128, 128])
  IO.print (shown [128])
  IO.print (shown [226, 130])
  IO.print (shown [226, 40, 161])
  IO.print (shown [255])
  IO.print "${(Bytes.fromNats [104, 255, 226, 130, 105, 240, 157, 132, 158]).toTextLossy}"
  -- The Unicode Standard's tables 3-8 to 3-11 (chapter 3, "U+FFFD
  -- Substitution of Maximal Subparts"): 8, 8, 5 and 2, and 4 replacements.
  IO.print "${(Bytes.fromNats [192, 175, 224, 128, 191, 240, 129, 130, 65]).toTextLossy}"
  IO.print "${(Bytes.fromNats [237, 160, 128, 237, 191, 191, 237, 175, 65]).toTextLossy}"
  IO.print "${(Bytes.fromNats [244, 145, 146, 147, 255, 65, 128, 191, 66]).toTextLossy}"
  IO.print "${(Bytes.fromNats [225, 128, 226, 240, 145, 146, 241, 191, 65]).toTextLossy}"
  IO.print "${"GET /".utf8} ${("GET /".utf8.slice 1 3).toNats} ${"€".utf8.find 0 (Bytes.fromNats [130])}"
