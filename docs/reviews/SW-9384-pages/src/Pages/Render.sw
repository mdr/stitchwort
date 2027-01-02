-- From notes to pages.
namespace Pages.Render
import Pages.Html (..)
import Pages.Note (..)
import Std (Char, List, Text)

--| The file that a note's page is written to.
def pageFile (name: Text): Text := name ++ ".html"

-- The characters of a file name that mean something else in an address.
def addressChar: Char → List Char
  | '%' => "%25".toList
  | '#' => "%23".toList
  | '?' => "%3F".toList
  | c => [c]

--| The address of a file beside the page. The `./` keeps a name with a colon
--| from being taken for an address of its own.
def besideAddress (file: Text): Text := "./" ++ Text.fromList (file.toList.flatMap addressChar)

def Target.address: Target → Text
  | Address url => url
  | ToNote name => besideAddress (pageFile name)

def linkHtml (address text: Text): Html := Element A [{ name = Href, value = address }] [Shown text]

def Inline.html: Inline → Html
  | Plain text => Shown text
  | Emphasis text => Element Em [] [Shown text]
  | Snippet text => Element Code [] [Shown text]
  | Link label target => linkHtml target.address label

def Line.html (line: Line): List Html := line.parts.map .html

def linesHtml: List Line → List Html
  | [] => []
  | [last] => last.html
  | [line, ..rest] => line.html ++ [Shown "\n", ..linesHtml rest]

def Level.tag: Level → Tag
  | Top => H1
  | Middle => H2
  | Low => H3

def Style.tag: Style → Tag
  | Dotted => Ul
  | Numbered => Ol

def Item.html (item: Item): Html :=
  let inner := match item.inner with
    | [] => []
    | lines => [Element Ul [] (lines.map (line => Element Li [] line.html))]
  Element Li [] (item.line.html ++ inner)

-- A heading of a page: where it is, and what the table of contents says of it.
type Entry = { id: Text, level: Level, text: Text }

def sectionId (number: Nat): Text := "section-${number}"

--| The headings of a note, numbered from `next`.
def entriesFrom (next: Nat): List Block → List Entry
  | [] => []
  | [Heading level line, ..rest] => [{ id = sectionId next, level, text = line.shown }, ..entriesFrom (next + 1) rest]
  | [_, ..rest] => entriesFrom next rest

def Block.html (block: Block) (number: Nat): Html := match block with
  | Heading level line => Element level.tag [{ name = Id, value = sectionId number }] line.html
  | Paragraph lines => Element P [] (linesHtml lines)
  | Bullets style items => Element style.tag [] (items.map .html)
  | CodeBlock _ lines _ => Element Pre [] [Element Code [] [Shown (Text.concat (lines.map (line => line ++ "\n")))]]

def blocksHtml (next: Nat): List Block → List Html
  | [] => []
  | [Heading level line, ..rest] => [(Heading level line).html next, ..blocksHtml (next + 1) rest]
  | [block, ..rest] => [block.html next, ..blocksHtml next rest]

def Entry.html (entry: Entry): Html :=
  Element Li [{ name = Class, value = "level-${entry.level.depth}" }] [linkHtml ("#" ++ entry.id) entry.text]

def contents (entries: List Entry): Html := Element Ul [] (entries.map .html)

def page (title: Text) (body: List Html): Html := Element Root [{ name = Lang, value = "en" }] [
  Element Head [] [Utf8, Element Title [] [Shown title]],
  Element Body [] body
]

def article (note: Note): Html := Element Article [] (blocksHtml 1 note.blocks)

def notePage (note: Note): Html := page note.title [
  Element Nav [] [linkHtml "./index.html" "All notes", contents (entriesFrom 1 note.blocks)],
  article note
]

def indexPage (notes: List Note): Html :=
  let item := (note: Note) => Element Li [] [linkHtml (besideAddress (pageFile note.name)) note.title]
  page "All notes" [Element H1 [] [Shown "All notes"], Element Ul [] (notes.sortOn .title |> .map item)]

type Page = { file: Text, html: Html }

--| Every page of the site, the index first.
def build (notes: List Note): List Page := [
  { file = "index.html", html = indexPage notes },
  ..notes.map (note => { file = pageFile note.name, html = notePage note })
]

def Page.text (page: Page): Text := "<!doctype html>\n" ++ page.html.print ++ "\n"
