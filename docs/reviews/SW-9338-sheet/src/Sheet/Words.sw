-- A text in quotes, its own quotes doubled, reads back as itself.
namespace Sheet.Words
import Sheet (..)
import Sheet.Read (words)
import Std (Char, Eq, List, NonEmptyList, Parse, Text)

def plain (piece: Text): Bool := piece.toList.all (!= '"')

theorem loopPlain ∀ (chars current: List Char) (done: List Text)
    (currentPlain: current.all (!= '"') = True)
    (donePlain: done.all plain = True):
    (Text.splitOnLoop ['"'] 0 current done chars 0).toList.all plain = True :=
  let ended: plain (Text.fromList (current.reverseOnto [])) = True :=
    List.allReverseOntoTrue (!= '"') current [] currentPlain byComputing
  let both: [Text.fromList (current.reverseOnto []), ..done].all plain = True := (ended, donePlain)
  match chars with
    | [] => rewrite NonEmptyList.reverseToList then List.allReverseTrue plain _ both
    | [char, ..others] =>
      match quote: char == '"' with
        | True => rewrite (cases: char = '"') then loopPlain others [] _ byComputing both
        | False =>
          rewrite (notQuote char others quote) then
            loopPlain others [char, ..current] done ((rewrite quote), currentPlain) donePlain

theorem notQuote ∀ (char: Char) (others: List Char)
    (apart: (char == '"') = False):
    Text.startsWithChars ['"'] [char, ..others] = False :=
  match found: Text.sameChar '"' char with
    | False => byComputing
    | True =>
      let same: char = '"' := (Text.sameCharSound '"' char found).flipped
      (rewrite same at apart then apart.read byComputing).impossible

theorem piecesPlain ∀ (text: Text): (text.splitOn "\"").toList.all plain = True :=
  loopPlain text.toList [] [] byComputing byComputing

def step (piece: Text): (List Char, Text) := (['"', '"'] ++ piece.toList, piece)

theorem joined ∀ (first: Text) (others: List Text):
    (Text.joinWith [first, ..others] "\"\"").toList = first.toList ++ Parse.joinReads (others.map step) :=
  match others with
    | [] => rewrite List.appendNil
    | [next, ..later] =>
      let more: (Text.joinWith [next, ..later] "\"\"").toList = next.toList ++ Parse.joinReads (later.map step) :=
        joined next later
      Eq.cong (text => first.toList ++ ['"', '"', ..text]) more

theorem values ∀ (pieces: List Text): Parse.stepValues (pieces.map step) = pieces := match pieces with
  | [] => byComputing
  | [piece, ..others] => Eq.cong (others => [piece, ..others]) (values others)

theorem quoteNext ∀ (pieces: List Text) (rest: List Char):
    (Parse.joinReads (pieces.map step) ++ ['"', ..rest]).takeWhile (!= '"') = [] :=
  match pieces with
    | [] => byComputing
    | [_, .._] => byComputing

theorem rounds ∀ (pieces: List Text)
    (allPlain: pieces.all plain = True) (rest: List Char)
    (ends: Parse.Declines (() => Parse.text "\"\"") ['"', ..rest]):
    Parse.ManyRuns (() => Parse.sepStep (() => Parse.takeWhile (!= '"')) (() => Parse.text "\"\"")) (pieces.map step) [
      '"',
      ..rest
    ] :=
  match pieces with
    | [] => Parse.declinesSepStep _ _ _ ends
    | [piece, ..others] => (
      cases,
      Parse.runsSepStep
        (() => Parse.takeWhile (!= '"'))
        (() => Parse.text "\"\"")
        ['"', '"']
        piece.toList _
        piece
        (Parse.runsText "\"\"" _)
        (Parse.runsTakeWhile (!= '"') piece.toList _ allPlain.left (quoteNext others rest)),
      rounds others allPlain.right rest ends
    )

theorem wordsReads ∀ (text: Text) (blanks rest: List Char)
    (spaces: blanks.all Parse.isSpace = True)
    (clean: rest.takeWhile Parse.isSpace = [])
    (ends: Parse.Declines (() => Parse.text "\"\"") ['"', ..blanks ++ rest]):
    Parse.Runs words ((quoted text).toList ++ blanks) rest text :=
  let pieces := text.splitOn "\""
  let first := pieces.head
  let others := pieces.tail
  let read := first.toList ++ Parse.joinReads (others.map step)
  let parts: pieces.toList = [first, ..others] := byComputing
  let doubled: (text.replace "\"" "\"\"").toList = read :=
    (Eq.cong (pieces => (Text.joinWith pieces "\"\"").toList) parts).trans (joined first others)
  let whole: (quoted text).toList ++ blanks = ['"'] ++ read ++ ['"'] ++ blanks :=
    Eq.cong (text => ['"', ..text]) (rewrite doubled, List.appendAssoc)
  let back: (NonEmptyList.cons first (Parse.stepValues (others.map step))).toList.joinWith "\"" = text :=
    rewrite values others, NonEmptyList.consToList first others, parts.flipped then Text.joinWithSplitOn text "\""
  let (firstPlain, othersPlain): ([first, ..others].all plain = True) := rewrite parts.flipped then piecesPlain text
  rewrite whole then
    Parse.runsBind
      (() => Parse.char '"') _
      ['"']
      (read ++ ['"'] ++ blanks) _
      rest
      ()
      text
      byComputing
      (Parse.runsChar '"' _)
      (Parse.runsBind
        (() => Parse.sepBy1 (() => Parse.takeWhile (!= '"')) (() => Parse.text "\"\"")) _
        read
        (['"'] ++ blanks) _
        rest
        (NonEmptyList.cons first (Parse.stepValues (others.map step)))
        text
        byComputing
        (Parse.runsSepBy1 _ _ first.toList first
          (others.map step) _
          (Parse.runsTakeWhile (!= '"') first.toList _ firstPlain (quoteNext others (blanks ++ rest)))
          (rounds others othersPlain (blanks ++ rest) ends))
        (Parse.runsBind
          (() => Parse.char '"') _
          ['"']
          blanks _
          rest
          ()
          text
          byComputing
          (Parse.runsChar '"' _)
          (Parse.runsBind Parse.spaces _ blanks [] _ rest () text
            (rewrite List.appendNil)
            (Parse.runsSpaces blanks rest spaces clean)
            (rewrite back then Parse.runsPure text rest))))
