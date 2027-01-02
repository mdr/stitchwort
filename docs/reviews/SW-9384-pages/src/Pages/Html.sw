-- A small type for HTML, and how it is printed. Pages are built from it, so a
-- tag can't be left open and a text can't be taken for markup.
namespace Pages.Html
import Std (Char, List, Text)

type Tag =
  | Root
  | Head
  | Title
  | Body
  | Nav
  | Article
  | H1
  | H2
  | H3
  | P
  | Ul
  | Ol
  | Li
  | Pre
  | Code
  | Em
  | A

def Tag.name: Tag → Text
  | Root => "html"
  | Head => "head"
  | Title => "title"
  | Body => "body"
  | Nav => "nav"
  | Article => "article"
  | H1 => "h1"
  | H2 => "h2"
  | H3 => "h3"
  | P => "p"
  | Ul => "ul"
  | Ol => "ol"
  | Li => "li"
  | Pre => "pre"
  | Code => "code"
  | Em => "em"
  | A => "a"

type AttrName = | Href | Id | Class | Lang

def AttrName.name: AttrName → Text
  | Href => "href"
  | Id => "id"
  | Class => "class"
  | Lang => "lang"

type Attr = { name: AttrName, value: Text }

type Html =
  | Shown (text: Text)
  | Element (tag: Tag) (attrs: List Attr) (kids: List Html)
  | Utf8 -- `<meta charset="utf-8">`, the one tag here that is never closed

def escapeChar: Char → List Char
  | '&' => "&amp;".toList
  | '<' => "&lt;".toList
  | '>' => "&gt;".toList
  | '"' => "&quot;".toList
  | c => [c]

def escapeAll: List Char → List Char
  | [] => []
  | [c, ..rest] => escapeChar c ++ escapeAll rest

--| `text` as it is written in a page, between tags or in an attribute.
def escape (text: Text): Text := Text.fromList (escapeAll text.toList)

def Attr.pieces (attr: Attr): List Text := [" ", attr.name.name, "=\"", escape attr.value, "\""]

-- The printed text in pieces, joined once at the end: joining at each element
-- would copy the page once for each level.
def Html.pieces: Html → List Text
  | Shown text => [escape text]
  | Utf8 => ["<meta charset=\"utf-8\">"]
  | Element tag attrs kids =>
    ["<", tag.name, ..attrs.flatMap Attr.pieces, ">", ..Html.piecesAll kids, "</", tag.name, ">"]

def Html.piecesAll: List Html → List Text
  | [] => []
  | [first, ..rest] => first.pieces ++ Html.piecesAll rest

def Html.print (html: Html): Text := Text.concat html.pieces
