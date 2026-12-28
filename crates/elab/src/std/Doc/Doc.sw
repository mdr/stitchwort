--| The layout engine's documents: what to print and where lines may break,
--| after Wadler's "A prettier printer" and Prettier. A port of the core of
--| the Rust formatter's engine (`crates/fmt/src/printer/engine.rs`): the
--| pieces Sprig's rules need, without `Verbatim` and text blocks.
--|
--| A `Group` prints on one line if all of it, plus whatever must follow it
--| on that line, fits in the width; otherwise every break directly in it
--| breaks, and each inner group decides again for itself. Width is counted
--| in characters: `∀` and `→` are one column each.

import Doc (..)
import Bool (not)

--| A document: what to print and where lines may break, for `Doc.print` to lay out
--| in a given width.
type Doc =
  --| No output at all: it takes no width and no line.
  | Nothing
  --| Text without line breaks, and its width in characters.
  | Chunk (text: Text) (width: Nat)
  --| A space if its group prints flat, otherwise a line break.
  | Line
  --| Nothing if its group prints flat, otherwise a line break.
  | SoftLine
  --| Always a line break. A group holding one never prints flat.
  | HardLine
  --| An empty line here, if this is the start of a line and the line before
  --| isn't already empty: an author's kept blank line.
  | Blank
  --| The contents, with line breaks indented this many more columns.
  | Nest (indent: Nat) (inner: Doc)
  --| The contents, with line breaks indented to the column this starts
  --| at: the parts of `(let x := e; body)` line up inside the bracket.
  | Align (inner: Doc)
  --| As `Align`, except that where this starts a line the breaks go 2
  --| columns in rather than to the line's own column: a line ending in `;`
  --| followed by a line at its block's column ends the block instead of
  --| continuing the sequence.
  | AlignInset (inner: Doc)
  --| The contents, with line breaks indented to the line this starts on, if
  --| that line is more than `slack` columns right of the indentation in
  --| force. A block puts its first line there, and a later line left of it
  --| would end the block: the `else` of an `if` that starts one, or a
  --| `calc`'s steps, which are written 2 further in.
  | FromLine (slack: Nat) (inner: Doc)
  --| An element a comment moves to a line of its own: its continuation
  --| lines are indented from where its first line lands, not from the
  --| construct that holds it, since a line left of that first line would
  --| end the block the element opens there. A trailing comment waiting
  --| when it starts ends the line first, as a comment break.
  | Displaced (inner: Doc)
  --| Printed flat if it fits, otherwise with every line in it broken.
  --| `hard` says it holds a hard break, so it never prints flat.
  | Group (inner: Doc) (hard: Bool)
  --| A `Group` that prints flat only if its line then ends within `max`
  --| columns, however wide the page is: a type declaration's constructors
  --| or fields.
  | NarrowGroup (max: Nat) (inner: Doc) (hard: Bool)
  --| A `Group` whose decision, flat or broken, the printer records under
  --| `id` for the `IfBroken`s after it.
  | IdGroup (id: Nat) (inner: Doc) (hard: Bool)
  --| `broken` if the `IdGroup` with this id printed broken, otherwise
  --| `flat` (also when no such group has printed yet): a body below a
  --| header that broke.
  | IfBroken (id: Nat) (broken: Doc) (flat: Doc)
  | Concat (docs: List Doc)
  --| Items separated by line breaks that break only where the next item
  --| doesn't fit on the line.
  | Fill (items: List Doc)
  --| The contents printed flat whatever their width; as an option of a
  --| `Choice`, it is taken only if it fits.
  | Flatten (inner: Doc)
  --| The first option whose first line (and what follows it on that line)
  --| fits; the last if none does.
  | Choice (options: List Doc)
  --| A line below at +2 holding the doc; as an option of a `Choice` it is
  --| taken only if the doc fits flat on that one line.
  | OneLineBelow (inner: Doc)
  --| A trailing comment: printed, after one space, at the end of the line
  --| it is on, after any `Closing` that joins that line. A group that
  --| would put a chunk after it breaks; a chunk that still follows it on
  --| the line starts the next line instead (a comment break), indented as
  --| a continuation line. Spaces after it, a flat `Line`'s included, are
  --| held back and written only before a `Closing`.
  | LineSuffix (comment: Text)
  --| A closing bracket or a comma: text that stays on its line when a
  --| trailing comment waits there, written before the comment. Which
  --| closers share a comment's line is the layout's choice, so the printed
  --| comment follows them and reading puts it back (rule N).
  | Closing (text: Text)
  --| A line break here unless at the start of a line: before an own-line
  --| comment. A line started this way is a comment break, and the lines
  --| after it up to the next code, that code's included, are indented at
  --| least as deep (the comment floor).
  | LineStart
  --| A line break at the indentation in force, or at the start of a line,
  --| that line moved there: own-line comments before a closing bracket, at
  --| its items' indentation.
  | LineStartHere
  --| Notes the indentation of the line this is on, for the `CloserLine`
  --| with the same key: before an opening bracket whose closer comments
  --| may put on a line of its own.
  | Mark (key: Nat)
  --| A line break for a closing bracket that comments put on a line of
  --| its own: at the indentation in force, unless a line printed since
  --| the `Mark` with the same key is at or left of that, which would make
  --| the bracket a line of the block that line starts; then at the marked
  --| line's indentation, if that is less. It ends the comment floor. At
  --| the start of a line with no trailing comment waiting (a break before
  --| it ended the line already) it moves that line there instead.
  | CloserLine (key: Nat)
  --| Forces every group around it to break.
  | BreakParent

--| Text without line breaks, as a chunk as wide as it is long in characters.
def Doc.text (text: Text): Doc := Chunk text text.length

--| A group, which holds a hard break exactly when its contents do.
def Doc.group (inner: Doc): Doc := Group inner inner.forcesBreak

--| A narrow group, which holds a hard break exactly when its contents do.
def Doc.narrowGroup (inner: Doc) (max: Nat): Doc := NarrowGroup max inner inner.forcesBreak

--| An id group, which holds a hard break exactly when its contents do.
def Doc.idGroup (inner: Doc) (id: Nat): Doc := IdGroup id inner inner.forcesBreak

--| The docs in order, leaving out the empty ones.
def Doc.concat (docs: List Doc): Doc := match docs.filter (doc => not doc.isEmpty) with
  | [] => Doc.Nothing
  | [only] => only
  | several => Concat several

--| The docs with `separator` between each two.
@[noReceiver]
def Doc.joined (docs: List Doc) (separator: Doc): Doc := Doc.concat (Doc.joinedWith separator docs)

--| The docs with `separator` between each two, as a list.
def Doc.joinedWith (separator: Doc): (docs: List Doc) → List Doc
  | [] => []
  | [only] => [only]
  | [doc, ..docs] => [doc, separator, ..Doc.joinedWith separator docs]

--| Whether the doc is `Nothing`.
def Doc.isEmpty: Doc → Bool := matches | Doc.Nothing

--| Whether printing this always breaks a line, so a group around it can't
--| be flat.
def Doc.forcesBreak: Doc → Bool
  | HardLine | LineStart | LineStartHere | CloserLine _ | BreakParent | OneLineBelow _ => True
  | Group _ hard | NarrowGroup _ _ hard | IdGroup _ _ hard => hard
  | IfBroken _ broken flat => broken.forcesBreak && flat.forcesBreak
  | Nest _ inner | Align inner | AlignInset inner | FromLine _ inner | Displaced inner | Flatten inner =>
    inner.forcesBreak
  | Concat docs | Fill docs => Doc.anyForcesBreak docs
  | Choice options => Doc.allForceBreak options
  | _ => False

--| Whether any of the docs forces a break.
def Doc.anyForcesBreak: List Doc → Bool
  | [] => False
  | [doc, ..docs] => doc.forcesBreak || Doc.anyForcesBreak docs

--| Whether every one of the docs forces a break (true of none).
def Doc.allForceBreak: List Doc → Bool
  | [] => True
  | [doc, ..docs] => doc.forcesBreak && Doc.allForceBreak docs

--| The number of nodes, which bounds the printer's steps: each node is
--| pushed on its work list at most twice.
def Doc.size: Doc → Nat
  | Nest _ inner |
      Group inner _ |
      NarrowGroup _ inner _ |
      Align inner |
      AlignInset inner |
      FromLine _ inner |
      Displaced inner |
      IdGroup _ inner _ => 1 + inner.size
  | IfBroken _ broken flat => 1 + broken.size + flat.size
  | Flatten inner => 1 + inner.size
  | OneLineBelow inner => 2 + inner.size
  | Concat docs => 1 + Doc.sizes docs
  | Fill items => 1 + 2 * Doc.sizes items
  | Choice options => 1 + Doc.sizes options
  | _ => 1

--| The sizes of the docs, added up.
def Doc.sizes: List Doc → Nat
  | [] => 0
  | [doc, ..docs] => doc.size + Doc.sizes docs
