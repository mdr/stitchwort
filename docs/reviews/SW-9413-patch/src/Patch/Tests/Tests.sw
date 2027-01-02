namespace Patch.Tests
import Patch (..)
import Patch.Cli (program)
import Std (Disk, Files, IO, List, Nat, Text)

def words (text: Text): List Text := text.splitList ' '

test "nothing to nothing" := diff ([]: List Nat) [] == []
test "all new" := diff [] [1, 2] == [Insert 1, Insert 2]
test "all gone" := diff [1, 2] [] == [Delete 1, Delete 2]
test "the same" := diff [1, 2, 3] [1, 2, 3] == [Keep 1, Keep 2, Keep 3]
test "one line changed" := diff [1, 2, 3] [1, 5, 3] == [Keep 1, Delete 2, Insert 5, Keep 3]
test "the textbook example" :=
  (diff "ABCBDAB".toList "BDCABA".toList).count .isKeep == 4
    ∧ diff "ABCBDAB".toList "BDCABA".toList == plainDiff "ABCBDAB".toList "BDCABA".toList

def old: Text := "a\nb\nc\nd\ne\nf\ng\nh\ni\nj\nk\nl\n"
def new: Text := "a\nB\nc\nd\ne\nf\ng\nh\ni\nj\nk\nl\nm\n"

test "two hunks" := printPatch (diffTexts old new) == """
  @@ -1,5 +1,5 @@
   a
  -b
  +B
   c
   d
   e
  @@ -10,4 +10,5 @@
   j
   k
   l
  +m
  """ ++ " \n"

def there (old new: Text): Bool := applyText (printPatch (diffTexts old new)) old == Ok new
def back (old new: Text): Bool := unapplyText (printPatch (diffTexts old new)) new == Ok old

-- Pairs that a line-by-line tool gets wrong.
def awkward: List Text := ["", "\n", "\n\n", "a", "a\n", "a\r\n", "a\r\nb", old, new, "@@ -1,1 +1,1 @@\n",
  "-a\n+b\n c\n", "\\ no newline\n", "naïve\n\u{1F600}\n", "<<<<<<< mine\n"]

test "every awkward pair, there and back" := awkward.all (x => awkward.all (y => there x y ∧ back x y))

-- There are no property tests: lists from a small generator instead.
def randomList (seed size: Nat): List Nat := match size with
  | Zero => []
  | Succ rest => [(seed / 65536) % 4, ..randomList ((seed * 1103515245 + 12345) % 2147483648) rest]

def holdsFor (seed: Nat): Bool :=
  let xs := randomList seed (seed % 9)
  let ys := randomList (seed * 7 + 1) (seed / 9 % 9)
  let edits := diff xs ys
  applyEdits edits xs == Some ys
    && applyEdits (reverseEdits edits) ys == Some xs
    && edits == plainDiff xs ys
    && applyHunks (hunksOf (seed % 3) edits) xs == Ok ys
    && applyHunks (reverseHunks (hunksOf (seed % 4) edits)) ys == Ok xs
    && settled (merge xs xs ys) == Some ys
    && settled (merge xs ys xs) == Some ys
    && settled (merge xs ys ys) == Some ys

test "random lists" := (1 ..= 400).all holdsFor

test "a clean merge" := settled (merge [1, 2, 3, 4, 5] [1, 9, 3, 4, 5] [1, 2, 3, 4, 8]) == Some [1, 9, 3, 4, 8]
test "a conflict" :=
  merge [1, 2, 3] [1, 5, 3] [1, 6, 3]
    == [Settled [], Settled [1], Conflict { base = [2], mine = [5], theirs = [6] }, Settled [3], Settled []]

test "a header that says too much" :=
  readPatch "@@ -1,2 +1,1 @@\n a\n" == Err "line 1: the header says 2 old lines, but 1 follow"
test "a line with no mark" :=
  readPatch "@@ -1,1 +1,1 @@\na\n" == Err "line 2: expected '@@', or a line that starts with ' ', '-' or '+', got 'a'"
test "a header that isn't one" :=
  readPatch "@@ -1,x +1,1 @@\n a\n"
    == Err "line 1: expected a hunk's header such as '@@ -3,7 +3,8 @@', got '@@ -1,x +1,1 @@'"
test "edits with no header" := !(readPatch " a\n").isOk
test "a hunk that doesn't fit" :=
  applyText (printPatch (diffTexts old new)) (old.replace "b" "x")
    == Err "hunk 1 doesn't fit: line 2 should be \"b\", but it is \"x\""
test "a second hunk past the end" :=
  applyText (printPatch (diffTexts old new)) "a\nb\nc\nd\ne\n"
    == Err "hunk 2 starts at line 10, but the file ends at line 6"

def files: Disk :=
  Disk.fromList [("old".toPath, old), ("new".toPath, new), ("patch".toPath, printPatch (diffTexts old new))]

def status (arguments: List Text): Nat :=
  (IO.simulate [] (() => (Files.simulate files (() => program arguments)).snd)).snd.toNat

test "exit statuses" :=
  [
        ["diff", "old", "old"],
        ["diff", "old", "new"],
        ["diff", "old", "gone"],
        ["apply", "old", "patch"],
        ["apply", "new", "patch"],
        ["apply", "--reverse", "new", "patch"],
        ["merge", "old", "new", "new"],
        []
      ].map status
    == [0, 1, 2, 0, 2, 0, 0, 2]

test "a conflict as printed" := textOf (printMerge (merge (piecesOf "a\nb\n") (piecesOf "a\nm\n") (piecesOf "a\nt\n")))
  == """
    a
    <<<<<<< mine
    m
    ||||||| base
    b
    =======
    t
    >>>>>>> theirs
    """

test "blanks at line ends ignored" := looseDiffTexts "a \nb\r\nc" "a\nb\t\nc  " == []
test "blanks at line starts are not" := printPatch (looseDiffTexts "a \nb" "a\n b") == "@@ -1,2 +1,2 @@\n a \n-b\n+ b\n"
