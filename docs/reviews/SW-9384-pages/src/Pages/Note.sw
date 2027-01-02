-- What a note is, once it has been read.
namespace Pages.Note
import Std (List, Text)

type Target = | Address (url: Text) | ToNote (name: Text)

type Inline =
  | Plain (text: Text)
  | Emphasis (text: Text)
  | Snippet (text: Text)
  | Link (label: Text) (target: Target)

-- A line of the file, with its number there, counted from 1.
type Line = { number: Nat, parts: List Inline }

type Style = | Dotted | Numbered

type Item = { line: Line, inner: List Line }

type Level = | Top | Middle | Low

type Block =
  | Heading (level: Level) (line: Line)
  | Paragraph (lines: List Line)
  | Bullets (style: Style) (items: List Item)
  | CodeBlock (opened: Nat) (lines: List Text) (closed: Bool)

type Note = { name: Text, file: Text, blocks: List Block }

def Level.depth: Level → Nat
  | Top => 1
  | Middle => 2
  | Low => 3

--| The words a reader sees.
def Inline.shown: Inline → Text
  | Plain text => text
  | Emphasis text => text
  | Snippet text => text
  | Link label _ => label

def Line.shown (line: Line): Text := Text.concat (line.parts.map .shown)

def Block.heading: Block → Option (Level, Line) := match some | Heading level line => (level, line)

--| The text of the first heading, or the note's name if it has none.
def Note.title (note: Note): Text := match note.blocks.findMap Block.heading with
  | Some (_, line) => line.shown
  | None => note.name

def Block.lines: Block → List Line
  | Heading _ line => [line]
  | Paragraph lines => lines
  | Bullets _ items => items.flatMap (item => [item.line, ..item.inner])
  | CodeBlock _ _ _ => []

def Inline.linked: Inline → Option Text := match some | Link _ (ToNote name) => name

--| The names of the notes that this one links to, each with its line.
def Note.links (note: Note): List (Nat, Text) :=
  [ for block in note.blocks,
        line in block.lines,
        some (Some name) in line.parts.map Inline.linked =>
    (line.number, name) ]
