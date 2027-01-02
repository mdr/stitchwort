namespace Pages.Tests
import Pages.Check (..)
import Pages.Html (..)
import Pages.Note (..)
import Pages.Read (..)
import Pages.Render (..)
import Std (List, Text)

def noteOf (name source: Text): Note := { name, file = name ++ ".md", blocks = blocks source }

def line (number: Nat) (text: Text): Line := { number, parts = [Plain text] }

test "inline markup" :=
  inlines "a *b* `c<d` [e](http://f) [g][tea]"
    == [
      Plain "a ",
      Emphasis "b",
      Plain " ",
      Snippet "c<d",
      Plain " ",
      Link "e" (Address "http://f"),
      Plain " ",
      Link "g" (ToNote "tea")
    ]
test "marks that aren't closed are ordinary" := inlines "2 * 3 *x [y] `" == [Plain "2 * 3 *x [y] `"]
test "blocks" :=
  blocks "# Tea\none\ntwo\n\n- a\n  - b\n- c\n```\n# x\n```\nend"
    == [
      Heading Top (line 1 "Tea"),
      Paragraph [line 2 "one", line 3 "two"],
      Bullets Dotted [{ line = line 5 "a", inner = [line 6 "b"] }, { line = line 7 "c", inner = [] }],
      CodeBlock 8 ["# x"] True,
      Paragraph [line 11 "end"]
    ]
test "numbered lists" :=
  blocks "1. a\n  - b\n7. c\n- d\ne. f"
    == [
      Bullets Numbered [{ line = line 1 "a", inner = [line 2 "b"] }, { line = line 3 "c", inner = [] }],
      Bullets Dotted [{ line = line 4 "d", inner = [] }],
      Paragraph [line 5 "e. f"]
    ]
test "a numbered list" := ((Bullets Numbered []).html 1).print == "<ol></ol>"
test "an empty note" := blocks "" == []
test "no final line break" := blocks "a" == blocks "a\n"

test "escaping" := escape "a<b> & \"ü😀\"" == "a&lt;b&gt; &amp; &quot;ü😀&quot;"
test "an attribute is escaped" := (linkHtml "a\"b" "c<d").print == "<a href=\"a&quot;b\">c&lt;d</a>"
test "a page" :=
  (article (noteOf "tea" "# *Tea* & co\nhot\n- x\n  - y")).print
    == "<article><h1 id=\"section-1\"><em>Tea</em> &amp; co</h1><p>hot</p><ul><li>x<ul><li>y</li></ul></li></ul></article>"
test "contents" :=
  (contents (entriesFrom 1 (noteOf "tea" "# A\nx\n## B").blocks)).print
    == "<ul><li class=\"level-1\"><a href=\"#section-1\">A</a></li><li class=\"level-2\"><a href=\"#section-2\">B</a></li></ul>"
test "a note's address" := (ToNote "50% a:b#c?").address == "./50%25 a:b%23c%3F.html"
test "file names" := (build [noteOf "tea" "", noteOf "milk" ""]).map .file == ["index.html", "tea.html", "milk.html"]

test "what is wrong" :=
  (check [
        noteOf "a" "## Early\n[x][b] [y][nobody]\n# One\n### Three\n```\nopen",
        noteOf "b" "fine",
        { name = "b", file = "b.txt", blocks = [] },
        noteOf "index" ""
      ]).map .text
    == ["a.md:1: the first heading has level 2, not 1", "a.md:2: there is no note called 'nobody'",
      "a.md:4: a heading of level 3 after one of level 1", "a.md:5: this block of code is never closed",
      "b.txt:1: this note has the same name as b.md",
      "index.md:1: a note can't be called 'index': that page lists all notes"]
test "nothing wrong" := check [noteOf "a" "# A\n[b][b]", noteOf "b" "# B\n## C\n# D"] == []
