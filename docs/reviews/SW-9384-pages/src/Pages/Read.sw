-- Reading a note. The markup:
--   # , ## , ###       headings
--   1. one             an item of a numbered list, whatever the number
--   - one              a bullet;  two spaces and a dash, one inside it
--   ```                starts and ends a block of code
--   *emphasis*  `code`  [label](address)  [label][name of a note]
-- Any other line belongs to a paragraph; an empty line ends one. A mark that
-- isn't closed in its line is an ordinary character.
namespace Pages.Read
import Pages.Note (..)
import Std (Char, List, Text)

--| What stands before the first `mark`, and what comes after it.
def until (mark: Char): List Char → Option (List Char, List Char)
  | [] => None
  | [c, ..rest] =>
    if c == mark then Some ([], rest)
    else
      match until mark rest with
        | Some (inside, after) => Some ([c, ..inside], after)
        | None => None

def enclosed (mark: Char) (make: Text → Inline) (chars: List Char): Option (Inline, List Char) :=
  match until mark chars with
    | Some (inside, after) => Some (make (Text.fromList inside), after)
    | None => None

def link (chars: List Char): Option (Inline, List Char) := match until ']' chars with
  | Some (label, ['(', ..more]) => enclosed ')' (url => Link (Text.fromList label) (Address url)) more
  | Some (label, ['[', ..more]) => enclosed ']' (name => Link (Text.fromList label) (ToNote name)) more
  | _ => None

--| The piece of markup that `chars` starts with, if it does, and what follows.
def markup: List Char → Option (Inline, List Char)
  | ['*', ..rest] => if rest.head == Some ' ' then None else enclosed '*' Emphasis rest
  | ['`', ..rest] => enclosed '`' Snippet rest
  | ['[', ..rest] => link rest
  | _ => None

theorem untilShorter ∀ (mark: Char) (chars inside after: List Char)
    (h: until mark chars = Some (inside, after)):
    after.length < chars.length :=
  match chars with
    | [c, ..rest] =>
      match same: c == mark with
        | True => cases
        | False =>
          match found: until mark rest with
            | Some (within, left) =>
              let shorter := untilShorter mark rest within left found
              cases

theorem enclosedShorter ∀ (mark: Char) (make: Text → Inline) (chars: List Char) (piece: Inline) (after: List Char)
    (h: enclosed mark make chars = Some (piece, after)):
    after.length < chars.length :=
  match found: until mark chars with
    | Some (inside, left) =>
      let shorter := untilShorter mark chars inside left found
      cases

theorem linkShorter ∀ (chars: List Char) (piece: Inline) (after: List Char)
    (h: link chars = Some (piece, after)):
    after.length < chars.length :=
  match found: until ']' chars with
    | Some (label, ['(', ..more]) =>
      let first := untilShorter ']' chars label ['(', ..more] found
      let second := enclosedShorter ')' _ more piece after h
      arithmetic
    | Some (label, ['[', ..more]) =>
      let first := untilShorter ']' chars label ['[', ..more] found
      let second := enclosedShorter ']' _ more piece after h
      arithmetic

theorem markupShorter ∀ (chars: List Char) (piece: Inline) (after: List Char)
    (h: markup chars = Some (piece, after)):
    after.length < chars.length :=
  match chars with
    | ['*', ..rest] =>
      match spaced: rest.head == Some ' ' with
        | False => arithmetic [enclosedShorter '*' Emphasis rest piece after h]
    | ['`', ..rest] => arithmetic [enclosedShorter '`' Snippet rest piece after h]
    | ['[', ..rest] => arithmetic [linkShorter rest piece after h]

-- `plain` holds the ordinary characters since the last markup, last first.
def flush: List Char → List Inline
  | [] => []
  | plain => [Plain (Text.fromList plain.reverse)]

def inlinesFrom (plain chars: List Char): List Inline
    decreasing chars.length
:=
  match chars with
    | [] => flush plain
    | [c, ..rest] =>
      match found: markup [c, ..rest] with
        | Some (piece, after) =>
          flush plain ++ [piece, ..inlinesFrom [] after [decreasing := markupShorter [c, ..rest] piece after found]]
        | None => inlinesFrom [c, ..plain] rest

def inlines (text: Text): List Inline := inlinesFrom [] text.toList

type Kind =
  | Blank
  | Fence
  | Head (level: Level) (text: Text)
  | Bullet (style: Style) (text: Text)
  | InnerBullet (text: Text)
  | Words

def classify: Text → Kind
  | "```" ++ _ => Fence
  | "# " ++ text => Head Top text
  | "## " ++ text => Head Middle text
  | "### " ++ text => Head Low text
  | "- " ++ text => Bullet Dotted text
  | "  - " ++ text => InnerBullet text
  | line =>
    match line.splitOnce ". " with
      | Some (number, text) if number.toNat.isSome => Bullet Numbered text
      | _ => if line.trim == "" then Blank else Words

-- The block that the lines so far have left open. Its lines, items and inner
-- items are last first.
type Open =
  | Nothing
  | InParagraph (lines: List Line)
  | InBullets (style: Style) (items: List Item)
  | InCode (opened: Nat) (lines: List Text)

def Item.inOrder (item: Item): Item := { item | inner = item.inner.reverse }

def Open.close: Open → List Block
  | Nothing => []
  | InParagraph lines => [Paragraph lines.reverse]
  | InBullets style items => [Bullets style (items.reverse.map .inOrder)]
  | InCode opened lines => [CodeBlock opened lines.reverse False]

--| The blocks that `line` ends, and the block that is open after it.
def Open.next (open: Open) (number: Nat) (line: Text): (List Block, Open) :=
  let read := (text: Text) => ({ number, parts = inlines text }: Line)
  match open, classify line with
    | InCode opened lines, Fence => ([CodeBlock opened lines.reverse True], Nothing)
    | InCode opened lines, _ => ([], InCode opened [line, ..lines])
    | _, Fence => (open.close, InCode number [])
    | _, Blank => (open.close, Nothing)
    | _, Head level text => (open.close ++ [Heading level (read text)], Nothing)
    | InBullets style [last, ..before], InnerBullet text =>
      ([], InBullets style [{ last | inner = [read text, ..last.inner] }, ..before])
    | InBullets style items, Bullet style text => ([], InBullets style [{ line = read text, inner = [] }, ..items])
    | _, Bullet style text => (open.close, InBullets style [{ line = read text, inner = [] }])
    | _, InnerBullet text => (open.close, InBullets Dotted [{ line = read text, inner = [] }])
    | InParagraph lines, Words => ([], InParagraph [read line, ..lines])
    | _, Words => (open.close, InParagraph [read line])

def blocksFrom (open: Open) (number: Nat): List Text → List Block
  | [] => open.close
  | [line, ..rest] =>
    let (done, after) := open.next number line
    done ++ blocksFrom after (number + 1) rest

def blocks (text: Text): List Block := blocksFrom Nothing 1 text.lines
