-- What is proved of the pages.
namespace Pages.Spec
import Pages.Check (..)
import Pages.Html (..)
import Pages.Note (..)
import Pages.Read (..)
import Pages.Render (..)
import Std (auto, byDecision, Char, Eq, List, Map, Nat, Option, Set, Text, Void)

-- (a) Escaping.

--| The text that an escaped text stands for, as a browser reads it.
def unescapeAll: List Char → List Char
  | "&amp;" ++ rest => ['&', ..unescapeAll rest]
  | "&lt;" ++ rest => ['<', ..unescapeAll rest]
  | "&gt;" ++ rest => ['>', ..unescapeAll rest]
  | "&quot;" ++ rest => ['"', ..unescapeAll rest]
  | [c, ..rest] => [c, ..unescapeAll rest]
  | [] => []

def unescape (text: Text): Text := Text.fromList (unescapeAll text.toList)

theorem notAlone ∀ (mark c: Char) (differ: c ≠ mark): mark ∉ [c] := found =>
  match found with
    | Inl same => differ same
    | Inr none => none

theorem escapeCharIsSafe ∀ (c: Char): '<' ∉ escapeChar c ∧ '>' ∉ escapeChar c ∧ '"' ∉ escapeChar c := match c with
  | '&' => byDecision
  | '<' => byDecision
  | '>' => byDecision
  | '"' => byDecision
  | other => (notAlone '<' other auto, notAlone '>' other auto, notAlone '"' other auto)

theorem unescapeEscaped ∀ (c: Char) (rest: List Char): unescapeAll (escapeChar c ++ rest) = [c, ..unescapeAll rest] :=
  match c with
    | '&' => byComputing
    | '<' => byComputing
    | '>' => byComputing
    | '"' => byComputing
    | other => byComputing

theorem unescapeEscapeAll ∀ (chars: List Char): unescapeAll (escapeAll chars) = chars := match chars with
  | [] => byComputing
  | [c, ..rest] => rewrite unescapeEscaped c (escapeAll rest), unescapeEscapeAll rest

--| Unescaping what `escape` gives is the text again.
theorem unescapeEscape ∀ (text: Text): unescape (escape text) = text :=
  rewrite Text.toFromList (escapeAll text.toList), unescapeEscapeAll text.toList

theorem escapeAllIsSafe ∀ (mark: Char) (dangerous: mark ∈ ['<', '>', '"']) (chars: List Char): mark ∉ escapeAll chars :=
  match chars with
    | [] => none => none
    | [c, ..rest] => found =>
      match List.memAppend mark (escapeChar c) (escapeAll rest) found with
        | Inl here =>
          let (noLess, noGreater, noQuote) := escapeCharIsSafe c
          match dangerous with
            | Inl same => rewrite <- same at here then noLess here
            | Inr (Inl same) => rewrite <- same at here then noGreater here
            | Inr (Inr (Inl same)) => rewrite <- same at here then noQuote here
            | Inr (Inr (Inr none)) => none
        | Inr later => escapeAllIsSafe mark dangerous rest later

--| What `escape` gives holds none of the characters that would end a text, a
--| tag or an attribute's value.
theorem escapeIsSafe ∀ (text: Text): ∀ (mark ∈ ['<', '>', '"']) => mark ∉ (escape text).toList := mark dangerous =>
  rewrite Text.toFromList (escapeAll text.toList) then escapeAllIsSafe mark dangerous text.toList

-- (b) Tags.

-- A reader of tags. It goes through a page a character at a time and knows
-- only `<`, `>`, `"`, the space and `/`. `open` is the names of the elements
-- it is inside, innermost first.
type Reading =
  | Between (open: List (List Char))
  | Naming (open: List (List Char)) (name: List Char)
  | InTag (open: List (List Char)) (name: List Char)
  | InValue (open: List (List Char)) (name: List Char)
  | Wrong

-- At the `>` of a tag. A closing tag must name the innermost open element.
def tagEnd (open: List (List Char)) (name: List Char): Reading := match name with
  | ['/', ..closed] =>
    match open with
      | [innermost, ..rest] => if innermost == closed then Between rest else Wrong
      | [] => Wrong
  | _ => if name == "meta".toList || name == "!doctype".toList then Between open else Between [name, ..open]

def step: Reading → Char → Reading
  | Between open, '<' => Naming open []
  | Between open, _ => Between open
  | Naming open name, '>' => tagEnd open name
  | Naming open name, ' ' => InTag open name
  | Naming open name, c => Naming open (name ++ [c])
  | InTag open name, '>' => tagEnd open name
  | InTag open name, '"' => InValue open name
  | InTag open name, _ => InTag open name
  | InValue open name, '"' => InTag open name
  | InValue open name, _ => InValue open name
  | Wrong, _ => Wrong

def readFrom (start: Reading) (text: Text): Reading := text.toList.foldLeft start step

--| Every tag is closed, by a tag of its name, and no element ends before one
--| that was opened inside it.
def wellNested (text: Text): Bool := readFrom (Between []) text == Between []

test "the reader refuses" :=
  ["<p>", "</p>", "<p><em></p></em>", "<p", "<a href=\"x>y</a>", "<p>a</p></p>"].all (text => !wellNested text)
test "the reader accepts" := wellNested "<!doctype html><p class=\"a>b\">x<em>y</em><meta charset=\"utf-8\"></p>"

def readPieces (start: Reading) (pieces: List Text): Reading := pieces.foldLeft start readFrom

theorem readAppend ∀ (first second: Text) (start: Reading):
    readFrom start (first ++ second) = readFrom (readFrom start first) second :=
  List.foldLeftAppend first.toList start second.toList step

theorem readConcat ∀ (pieces: List Text) (start: Reading):
    readFrom start (Text.concat pieces) = readPieces start pieces :=
  match pieces with
    | [] => byComputing
    | [first, ..rest] =>
      calc readFrom start (Text.concat [first, ..rest])
        _ = (first.toList ++ (Text.concat rest).toList).foldLeft start step :=
          rewrite Text.concatToList [first, ..rest], Text.concatToList rest
        _ = readFrom (readFrom start first) (Text.concat rest) :=
          List.foldLeftAppend first.toList start (Text.concat rest).toList step
        _ = readPieces start [first, ..rest] := readConcat rest (readFrom start first)

theorem readPlain ∀ (open: List (List Char)) (chars: List Char)
    (safe: '<' ∉ chars):
    chars.foldLeft (Between open) step = Between open :=
  match chars with
    | [] => byComputing
    | ['<', ..rest] => Void.impossible (safe (Inl byComputing))
    | [c, ..rest] => readPlain open rest (found => safe (Inr found))

theorem readValue ∀ (open: List (List Char)) (name chars: List Char)
    (safe: '"' ∉ chars):
    chars.foldLeft (InValue open name) step = InValue open name :=
  match chars with
    | [] => byComputing
    | ['"', ..rest] => Void.impossible (safe (Inl byComputing))
    | [c, ..rest] => readValue open name rest (found => safe (Inr found))

theorem readEscaped ∀ (open: List (List Char)) (text: Text): readFrom (Between open) (escape text) = Between open :=
  readPlain open (escape text).toList (escapeIsSafe text '<' auto)

theorem readAttrValue ∀ (open: List (List Char)) (name: List Char) (text: Text):
    readFrom (InValue open name) (escape text) = InValue open name :=
  readValue open name (escape text).toList (escapeIsSafe text '"' auto)

--| An attribute leaves the reader in the same tag, whether it is the first
--| (the reader is then still at the tag's name) or a later one.
theorem readAttr ∀ (attr: Attr) (open: List (List Char)) (name: List Char):
    readPieces (InTag open name) attr.pieces = InTag open name
      ∧ readPieces (Naming open name) attr.pieces = InTag open name :=
  let value := readAttrValue open name attr.value
  let ended: readFrom (readFrom (InValue open name) (escape attr.value)) "\"" = InTag open name := rewrite value
  match attr.name with | Href | Id | Class | Lang => (ended, ended)

theorem readAttrs ∀ (attrs: List Attr) (open: List (List Char)) (name: List Char):
    readPieces (InTag open name) (attrs.flatMap Attr.pieces) = InTag open name :=
  match attrs with
    | [] => byComputing
    | [first, ..rest] =>
      calc readPieces (InTag open name) ([first, ..rest].flatMap Attr.pieces)
        _ = readPieces (readPieces (InTag open name) first.pieces) (rest.flatMap Attr.pieces) :=
          List.foldLeftAppend first.pieces (InTag open name) (rest.flatMap Attr.pieces) readFrom
        _ = InTag open name := rewrite (readAttr first open name).left then readAttrs rest open name

theorem readTagEnd ∀ (attrs: List Attr) (open: List (List Char)) (name: List Char) (after: List Text):
    readPieces (Naming open name) (attrs.flatMap Attr.pieces ++ [">", ..after]) = readPieces (tagEnd open name) after :=
  match attrs with
    | [] => byComputing
    | [first, ..rest] =>
      let more := [">", ..after]
      calc readPieces (Naming open name) ([first, ..rest].flatMap Attr.pieces ++ more)
        _ = readPieces (Naming open name) (first.pieces ++ (rest.flatMap Attr.pieces ++ more)) :=
          rewrite List.appendAssoc first.pieces (rest.flatMap Attr.pieces) more
        _ = readPieces (readPieces (Naming open name) first.pieces) (rest.flatMap Attr.pieces ++ more) :=
          List.foldLeftAppend first.pieces (Naming open name) _ readFrom
        _ = readPieces (readPieces (InTag open name) (rest.flatMap Attr.pieces)) more :=
          rewrite (readAttr first open name).right then List.foldLeftAppend (rest.flatMap Attr.pieces) _ more readFrom
        _ = readPieces (tagEnd open name) after := rewrite readAttrs rest open name

theorem readOpening ∀ (tag: Tag) (attrs: List Attr) (open: List (List Char)) (after: List Text):
    readPieces (Between open) ["<", tag.name, ..attrs.flatMap Attr.pieces, ">", ..after]
      = readPieces (Between [tag.name.toList, ..open]) after :=
  let end := readTagEnd attrs open tag.name.toList after
  cases tag then end

theorem readClosing ∀ (tag: Tag) (open: List (List Char)):
    readPieces (Between [tag.name.toList, ..open]) ["</", tag.name, ">"] = Between open :=
  cases tag then byComputing

--| Printed HTML leaves the reader inside the elements it was inside before.
theorem readHtml ∀ (html: Html) (open: List (List Char)): readPieces (Between open) html.pieces = Between open :=
  match html with
    | Shown text => readEscaped open text
    | Utf8 => byComputing
    | Element tag attrs kids =>
      calc readPieces (Between open) (Element tag attrs kids).pieces
        _ = readPieces (Between [tag.name.toList, ..open]) (Html.piecesAll kids ++ ["</", tag.name, ">"]) :=
          readOpening tag attrs open _
        _ = readPieces (readPieces (Between [tag.name.toList, ..open]) (Html.piecesAll kids)) ["</", tag.name, ">"] :=
          List.foldLeftAppend (Html.piecesAll kids) _ _ readFrom
        _ = Between open := rewrite readAllHtml kids [tag.name.toList, ..open] then readClosing tag open

theorem readAllHtml ∀ (kids: List Html) (open: List (List Char)):
    readPieces (Between open) (Html.piecesAll kids) = Between open :=
  match kids with
    | [] => byComputing
    | [first, ..rest] =>
      calc readPieces (Between open) (first.pieces ++ Html.piecesAll rest)
        _ = readPieces (readPieces (Between open) first.pieces) (Html.piecesAll rest) :=
          List.foldLeftAppend first.pieces _ _ readFrom
        _ = Between open := rewrite readHtml first open then readAllHtml rest open

--| In every page, as it is written to its file, every tag is closed and in the
--| right order, whatever the notes say.
theorem pageWellNested ∀ (page: Page): wellNested page.text :=
  let top := "<!doctype html>\n"
  let inside: readFrom (Between []) page.html.print = Between [] :=
    rewrite readConcat page.html.pieces (Between []) then readHtml page.html []
  let whole: readFrom (Between []) page.text = Between [] := calc readFrom (Between []) page.text
    _ = readFrom (readFrom (Between []) (top ++ page.html.print)) "\n" :=
      readAppend (top ++ page.html.print) "\n" (Between [])
    _ = readFrom (readFrom (Between []) page.html.print) "\n" := rewrite readAppend top page.html.print (Between [])
    _ = Between [] := rewrite inside
  whole

-- (c) The table of contents.

-- A heading as it is found in a page: its anchor, its level, its words.
type Found = { id: Option Text, level: Nat, text: Text }

def headingLevel: Tag → Option Nat := match some
  | H1 => 1
  | H2 => 2
  | H3 => 3

def Html.words: Html → Text
  | Shown text => text
  | Utf8 => ""
  | Element _ _ kids => Html.allWords kids

def Html.allWords: List Html → Text
  | [] => ""
  | [first, ..rest] => Html.words first ++ Html.allWords rest

def valueOf (name: AttrName) (attrs: List Attr): Option Text := attrs.find (attr => attr.name == name) |> .map .value

--| The `h1`, `h2` and `h3` elements anywhere in a piece of a page, in order.
def headings: Html → List Found
  | Element tag attrs kids =>
    match headingLevel tag with
      | Some level => [{ id = valueOf Id attrs, level, text = Html.allWords kids }]
      | None => allHeadings kids
  | _ => []

def allHeadings: List Html → List Found
  | [] => []
  | [first, ..rest] => headings first ++ allHeadings rest

-- A link as it is found in a page.
type Linked = { address: Option Text, text: Text }

--| The `a` elements anywhere in a piece of a page, in order.
def links: Html → List Linked
  | Element A attrs kids => [{ address = valueOf Href attrs, text = Html.allWords kids }]
  | Element _ _ kids => allLinks kids
  | _ => []

def allLinks: List Html → List Linked
  | [] => []
  | [first, ..rest] => links first ++ allLinks rest

def Found.link (found: Found): Linked := { address = found.id.map (id => "#" ++ id), text = found.text }

theorem sameCharacters ∀ (first second: Text) (same: first.toList = second.toList): first = second := calc first
  _ = Text.fromList first.toList := (Text.fromToList first).flipped
  _ = Text.fromList second.toList := rewrite same
  _ = second := Text.fromToList second

theorem appendNothing ∀ (text: Text): text ++ "" = text := sameCharacters _ _ (List.appendNil text.toList)

theorem concatCons ∀ (first: Text) (rest: List Text): Text.concat [first, ..rest] = first ++ Text.concat rest :=
  sameCharacters _ _ (rewrite Text.concatToList [first, ..rest], Text.concatToList rest)

theorem wordsOfInline ∀ (part: Inline): part.html.words = part.shown := match part with
  | Plain _ => byComputing
  | Emphasis text | Snippet text | Link text _ => appendNothing text

theorem wordsOfParts ∀ (parts: List Inline): Html.allWords (parts.map Inline.html) = Text.concat (parts.map .shown) :=
  match parts with
    | [] => byComputing
    | [first, ..rest] => rewrite concatCons first.shown (rest.map .shown), <- wordsOfInline first, <- wordsOfParts rest

theorem noHeadingsInLine ∀ (parts: List Inline): allHeadings (parts.map Inline.html) = [] := match parts with
  | [] => byComputing
  | [first, ..rest] => cases first then noHeadingsInLine rest

theorem noHeadingsInLines ∀ (lines: List Line): allHeadings (linesHtml lines) = [] := match lines with
  | [] => byComputing
  | [last] => noHeadingsInLine last.parts
  | [line, next, ..rest] =>
    rewrite allHeadingsAppend line.html [Shown "\n", ..linesHtml [next, ..rest]], noHeadingsInLine line.parts then
      noHeadingsInLines [next, ..rest]

theorem noHeadingsInInner ∀ (lines: List Line): allHeadings (lines.map (line => Element Li [] line.html)) = [] :=
  match lines with
    | [] => byComputing
    | [line, ..rest] => rewrite noHeadingsInLine line.parts then noHeadingsInInner rest

theorem noHeadingsInItem ∀ (item: Item): headings item.html = [] := match item with
  | { line, inner = [] } => rewrite allHeadingsAppend line.html [], noHeadingsInLine line.parts
  | { line, inner = [first, ..rest] } =>
    rewrite allHeadingsAppend line.html _, noHeadingsInLine line.parts, noHeadingsInInner [first, ..rest]

theorem noHeadingsInItems ∀ (items: List Item): allHeadings (items.map Item.html) = [] := match items with
  | [] => byComputing
  | [item, ..rest] => rewrite noHeadingsInItem item then noHeadingsInItems rest

theorem allHeadingsAppend ∀ (first second: List Html):
    allHeadings (first ++ second) = allHeadings first ++ allHeadings second :=
  match first with
    | [] => byComputing
    | [html, ..rest] =>
      rewrite List.appendAssoc (headings html) (allHeadings rest) (allHeadings second), allHeadingsAppend rest second

theorem headingsOfBlocks ∀ (blocks: List Block) (next: Nat):
    allHeadings (blocksHtml next blocks)
      = (entriesFrom next blocks).map (entry => { id = Some entry.id, level = entry.level.depth, text = entry.text }) :=
  match blocks with
    | [] => byComputing
    | [Heading level line, ..rest] => cases level then rewrite wordsOfParts line.parts, headingsOfBlocks rest (next + 1)
    | [Paragraph lines, ..rest] => rewrite noHeadingsInLines lines then headingsOfBlocks rest next
    | [Bullets style items, ..rest] => cases style then rewrite noHeadingsInItems items then headingsOfBlocks rest next
    | [CodeBlock _ _ _, ..rest] => headingsOfBlocks rest next

--| The links of the table of contents are the headings of the article: as
--| many, in the same order, with the same words, and each to the anchor of its
--| heading.
theorem contentsAreTheHeadings ∀ (note: Note):
    links (contents (entriesFrom 1 note.blocks)) = (headings (article note)).map .link :=
  rewrite headingsOfBlocks note.blocks 1, linksOfEntries (entriesFrom 1 note.blocks) then (List.mapMap _ _ _).flipped

theorem linksOfEntries ∀ (entries: List Entry):
    allLinks (entries.map Entry.html)
      = entries.map (entry => { address = Some ("#" ++ entry.id), text = entry.text }) :=
  match entries with
    | [] => byComputing
    | [entry, ..rest] => rewrite appendNothing entry.text, linksOfEntries rest

theorem sectionIdsDiffer ∀ (first second: Nat) (same: sectionId first = sectionId second): first = second :=
  let digits: Some first.toText = Some second.toText := calc Some first.toText
    _ = (sectionId first).stripPrefix "section-" := (Text.stripPrefixAppend "section-" first.toText).flipped
    _ = (sectionId second).stripPrefix "section-" := rewrite same
    _ = Some second.toText := Text.stripPrefixAppend "section-" second.toText
  let numbers: Some first = Some second := calc Some first
    _ = first.toText.toNat := (Text.toNatToText first).flipped
    _ = second.toText.toNat := rewrite Option.someInjective digits
    _ = Some second := Text.toNatToText second
  Option.someInjective numbers

theorem entryIsNumbered ∀ (blocks: List Block) (next: Nat) (id: Text)
    (isThere: id ∈ (entriesFrom next blocks).map .id):
    ∃ (number: Nat) => next ≤ number ∧ id = sectionId number :=
  match blocks with
    | [Heading level line, ..rest] =>
      match isThere with
        | Inl same => (next, Nat.leRefl next, same.flipped)
        | Inr later =>
          let (number, above, same) := entryIsNumbered rest (next + 1) id later
          (number, arithmetic, same)
    | [Paragraph _, ..rest] | [Bullets _ _, ..rest] | [CodeBlock _ _ _, ..rest] => entryIsNumbered rest next id isThere

--| No two headings of a page have the same anchor, so a link of the table of
--| contents can't go to another heading than its own.
theorem anchorsDiffer ∀ (blocks: List Block) (next: Nat): ((entriesFrom next blocks).map .id).Distinct :=
  match blocks with
    | [] => List.distinctNil [a := Text]
    | [Heading level line, ..rest] =>
      let fresh := found =>
        let (number, above, same) := entryIsNumbered rest (next + 1) (sectionId next) found
        let equal := sectionIdsDiffer next number same
        (arithmetic: Void)
      List.distinctCons (sectionId next) _ fresh (anchorsDiffer rest (next + 1))
    | [Paragraph _, ..rest] | [Bullets _ _, ..rest] | [CodeBlock _ _ _, ..rest] => anchorsDiffer rest next

-- (d) Links between notes.

-- Everything that `check` can find, before it is put in order.
def found (notes: List Note): List Problem :=
  let names := notes.map .name |> .toSet
  clashes Map.empty notes
    ++ notes.flatMap (note => deadLinks names note ++ skips note.file 0 note.blocks ++ unclosed note)

theorem cleanMeansNothing ∀ (notes: List Note)
    (clean: check notes = []) (problem: Problem)
    (isFound: problem ∈ found notes):
    Void :=
  let sorted: problem ∈ check notes :=
    (List.memSortOn problem _ (problem => (problem.file, problem.line))).backward isFound
  rewrite clean at sorted then sorted

theorem cleanMeansNoDeadLink ∀ (notes: List Note)
    (clean: check notes = []) (note: Note)
    (isThere: note ∈ notes) (problem: Problem)
    (dead: problem ∈ deadLinks (notes.map .name |> .toSet) note):
    Void :=
  let names := notes.map .name |> .toSet
  let all := (note: Note) => deadLinks names note ++ skips note.file 0 note.blocks ++ unclosed note
  let ofNote: problem ∈ all note := List.memAppendLeft problem (deadLinks names note) _ dead
  cleanMeansNothing notes clean problem
    (List.memAppendRight problem _ _ (List.memFlatMapIntro all note problem notes isThere ofNote))

theorem linkedNoteIsThere ∀ (notes: List Note)
    (clean: check notes = []) (note: Note)
    (isThere: note ∈ notes)
    (number: Nat) (name: Text)
    (linked: (number, name) ∈ note.links):
    name ∈ notes.map .name :=
  let names := notes.map .name |> .toSet
  match known: names.contains name with
    | True => (Set.containsFromListIff (notes.map .name) name).forward known
    | False =>
      let kept := List.memFilterIntro note.links (link => link.snd ∉ names) linked (rewrite known)
      let report := (link: (Nat, Text)) => ({ file = note.file, line = link.fst, what = NoSuchNote link.snd }: Problem)
      Void.impossible (cleanMeansNoDeadLink notes clean note isThere _ (List.memMap _ (number, name) kept report))

--| If `check` finds nothing, a page is built for every note that a note links to.
theorem linkedNotesAreBuilt ∀ (notes: List Note)
    (clean: check notes = []) (note: Note)
    (isThere: note ∈ notes)
    (number: Nat) (name: Text)
    (linked: (number, name) ∈ note.links):
    ∃ (page ∈ build notes) => page.file = pageFile name :=
  let (other, otherIsThere, same) :=
    List.memMapElim .name name notes (linkedNoteIsThere notes clean note isThere number name linked)
  let built :=
    List.memMap notes other otherIsThere (note => ({ file = pageFile note.name, html = notePage note }: Page))
  (_, Inr built, rewrite same)

def Line.targets (line: Line): List Target := line.parts.filterMap (match some | Link _ target => target)

--| Where the links that are written in a note lead, in order.
def Note.targets (note: Note): List Target := note.blocks.flatMap (block => block.lines.flatMap .targets)

def addresses (html: List Html): List (Option Text) := (allLinks html).map .address

def given (targets: List Target): List (Option Text) := targets.map (target => Some target.address)

theorem allLinksAppend ∀ (first second: List Html): allLinks (first ++ second) = allLinks first ++ allLinks second :=
  match first with
    | [] => byComputing
    | [html, ..rest] =>
      rewrite allLinksAppend rest second, List.appendAssoc (links html) (allLinks rest) (allLinks second)

theorem addressesAppend ∀ (first second: List Html):
    addresses (first ++ second) = addresses first ++ addresses second :=
  rewrite allLinksAppend first second then List.mapAppend (allLinks first) (allLinks second) _

theorem addressesCons ∀ (html: Html) (rest: List Html):
    addresses [html, ..rest] = (links html).map .address ++ addresses rest :=
  List.mapAppend (links html) (allLinks rest) _

theorem givenAppend ∀ (first second: List Target): given (first ++ second) = given first ++ given second :=
  List.mapAppend first second _

theorem addressesOfLine ∀ (parts: List Inline):
    addresses (parts.map Inline.html) = given ({ number = 0, parts }: Line).targets :=
  match parts with
    | [] => byComputing
    | [Plain _, ..rest] | [Emphasis _, ..rest] | [Snippet _, ..rest] => addressesOfLine rest
    | [Link _ target, ..rest] => Eq.cong (others => [Some target.address, ..others]) (addressesOfLine rest)

theorem addressesOfLines ∀ (lines: List Line): addresses (linesHtml lines) = given (lines.flatMap .targets) :=
  match lines with
    | [] => byComputing
    | [last] => rewrite List.appendNil last.targets then addressesOfLine last.parts
    | [line, next, ..rest] =>
      rewrite addressesAppend line.html [Shown "\n", ..linesHtml [next, ..rest]],
          givenAppend line.targets ([next, ..rest].flatMap .targets),
          addressesOfLine line.parts,
          addressesOfLines [next, ..rest]

theorem addressesOfInner ∀ (lines: List Line):
    addresses (lines.map (line => Element Li [] line.html)) = given (lines.flatMap .targets) :=
  match lines with
    | [] => byComputing
    | [line, ..rest] =>
      rewrite addressesCons (Element Li [] line.html) (rest.map (line => Element Li [] line.html)),
          givenAppend line.targets (rest.flatMap .targets),
          addressesOfInner rest,
          <- addressesOfLine line.parts

theorem addressesOfItem ∀ (item: Item):
    (links item.html).map .address = given ([item.line, ..item.inner].flatMap .targets) :=
  match item with
    | { line, inner = [] } =>
      rewrite List.appendNil line.targets, List.appendNil line.html then addressesOfLine line.parts
    | { line, inner = [first, ..rest] } =>
      let inner := Element Ul [] ([first, ..rest].map (line => Element Li [] line.html))
      calc addresses (line.html ++ [inner])
        _ = addresses line.html ++ addresses [inner] := addressesAppend line.html [inner]
        _ = given line.targets ++ given ([first, ..rest].flatMap .targets) :=
          rewrite addressesCons inner [],
              List.appendNil (addresses ([first, ..rest].map (line => Element Li [] line.html))),
              addressesOfInner [first, ..rest],
              addressesOfLine line.parts
        _ = given ([line, first, ..rest].flatMap .targets) := (givenAppend line.targets _).flipped

theorem addressesOfItems ∀ (items: List Item):
    addresses (items.map Item.html) = given (items.flatMap (item => [item.line, ..item.inner]) |> .flatMap .targets) :=
  match items with
    | [] => byComputing
    | [item, ..rest] =>
      rewrite addressesCons item.html (rest.map Item.html),
          addressesOfItem item,
          addressesOfItems rest,
          List.flatMapAppend .targets [item.line, ..item.inner] (rest.flatMap (item => [item.line, ..item.inner])),
          givenAppend ([item.line, ..item.inner].flatMap .targets) _

--| The links of a page's article are those written in the note, in order.
theorem addressesOfBlocks ∀ (blocks: List Block) (next: Nat):
    addresses (blocksHtml next blocks) = given (blocks.flatMap (block => block.lines.flatMap .targets)) :=
  match blocks with
    | [] => byComputing
    | [Heading level line, ..rest] =>
      let later := addressesOfBlocks rest (next + 1)
      let here: addresses line.html = given (line.targets ++ []) :=
        rewrite List.appendNil line.targets then addressesOfLine line.parts
      cases level then rewrite addressesCons _ (blocksHtml (next + 1) rest),
          givenAppend (line.targets ++ []) _,
          later,
          <- here
    | [Paragraph lines, ..rest] =>
      rewrite addressesCons (Element P [] (linesHtml lines)) (blocksHtml next rest),
          givenAppend (lines.flatMap .targets) _,
          addressesOfBlocks rest next,
          <- addressesOfLines lines
    | [Bullets style items, ..rest] =>
      let all := items.flatMap (item => [item.line, ..item.inner])
      cases style then rewrite addressesCons _ (blocksHtml next rest),
          givenAppend (all.flatMap .targets) _,
          addressesOfBlocks rest next,
          <- addressesOfItems items
    | [CodeBlock _ _ _, ..rest] => addressesOfBlocks rest next

theorem targetIsLink ∀ (note: Note) (name: Text)
    (isThere: ToNote name ∈ note.targets):
    ∃ (number: Nat) => (number, name) ∈ note.links :=
  let (block, hasBlock, inBlock) := List.memFlatMap.forward isThere
  let (line, hasLine, inLine) := List.memFlatMap.forward inBlock
  let (part, hasPart, leads) := (List.memFilterMap _ (ToNote name) line.parts).forward inLine
  let toNote: Inline.linked part = Some name := cases part
  let named: Some name ∈ line.parts.map Inline.linked := rewrite <- toNote then List.memMap line.parts part hasPart _
  (
    line.number,
    List.memFlatMapIntro _ block _ note.blocks hasBlock
      (List.memFlatMapIntro _ line _ block.lines hasLine
        ((List.memFilterMap _ _ (line.parts.map Inline.linked)).backward (Some name, named, byComputing)))
  )

--| If `check` finds nothing, each link in the article of a page either goes to
--| an address that its note gives, or to a page that is built.
theorem everyLinkLeadsSomewhere ∀ (notes: List Note)
    (clean: check notes = []) (note: Note)
    (isThere: note ∈ notes) (link: Linked)
    (inPage: link ∈ links (article note)):
    (∃ (url: Text) => Address url ∈ note.targets ∧ link.address = Some url)
      ∨ (∃ (page ∈ build notes) => link.address = Some (besideAddress page.file)) :=
  let found: link.address ∈ given note.targets :=
    rewrite <- addressesOfBlocks note.blocks 1 then List.memMap (links (article note)) link inPage .address
  let (target, given, same) := List.memMapElim _ link.address note.targets found
  match target with
    | Address url => Inl (url, given, same.flipped)
    | ToNote name =>
      let (number, linked) := targetIsLink note name given
      let (page, built, file) := linkedNotesAreBuilt notes clean note isThere number name linked
      Inr (page, built, rewrite file then same.flipped)

theorem cleanMeansNoClash ∀ (notes: List Note) (clean: check notes = []): clashes Map.empty notes = [] :=
  match clash: clashes Map.empty notes with
    | [] => byComputing
    | [problem, .._] =>
      let first: problem ∈ clashes Map.empty notes := rewrite clash then Inl byComputing
      Void.impossible (cleanMeansNothing notes clean problem (List.memAppendLeft problem _ _ first))

-- The names seen before a note are none of those from it on.
theorem namesDiffer ∀ (notes: List Note) (seen: Map Text Text)
    (clean: clashes seen notes = []):
    (notes.map .name).Distinct ∧ (∀ (name ∈ notes.map .name) => seen.get name = None ∧ name ≠ "index") :=
  match notes with
    | [] => (List.distinctNil [a := Text], cases)
    | [note, ..rest] =>
      match known: seen.get note.name with
        | None =>
          match index: note.name == "index" with
            | False =>
              let (apart, fresh) := namesDiffer rest (seen.insert note.name note.file) clean
              let new: note.name ∉ rest.map .name := again =>
                let taken := Map.getInsert seen note.name note.file
                rewrite (fresh note.name again).left at taken then cases
              let free: ∀ (name ∈ [note.name, ..rest.map .name]) => seen.get name = None ∧ name ≠ "index" :=
                name isThere =>
                  match isThere with
                    | Inl same => rewrite <- same then (known, index.read)
                    | Inr later =>
                      let (unseen, notIndex) := fresh name later
                      let other: name ≠ note.name := same => new (rewrite <- same then later)
                      ((rewrite Map.getInsertOther seen note.name note.file name other at unseen), notIndex)
              (List.distinctCons note.name _ new apart, free)

--| If `check` finds nothing, no two pages are written to the same file.
theorem filesDiffer ∀ (notes: List Note) (clean: check notes = []): ((build notes).map .file).Distinct :=
  let (apart, fresh) := namesDiffer notes Map.empty (cleanMeansNoClash notes clean)
  let files: (notes.map (note => ({ file = pageFile note.name, html = notePage note }: Page))).map .file
    = (notes.map .name).map pageFile :=
    rewrite List.mapMap, List.mapMap
  rewrite files then
    let notIndex: "index.html" ∉ (notes.map .name).map pageFile := isThere =>
      let (name, named, same) := List.memMapElim pageFile "index.html" (notes.map .name) isThere
      (fresh name named).right (sameFileSameName name "index" same)
    List.distinctCons "index.html" _ notIndex (List.distinctMap _ apart pageFile sameFileSameName)

theorem sameFileSameName ∀ (first second: Text) (same: pageFile first = pageFile second): first = second :=
  let names: Some first = Some second := calc Some first
    _ = (pageFile first).stripSuffix ".html" :=
      ((Text.stripSuffixSome (pageFile first) ".html" first).backward byComputing).flipped
    _ = (pageFile second).stripSuffix ".html" := rewrite same
    _ = Some second := (Text.stripSuffixSome (pageFile second) ".html" second).backward byComputing
  Option.someInjective names

-- (e) Nothing is lost.

--| A piece of a line as it is written in the note, with its marks.
def Inline.source: Inline → List Char
  | Plain text => text.toList
  | Emphasis text => ['*', ..text.toList, '*']
  | Snippet text => ['`', ..text.toList, '`']
  | Link label (Address url) => ['[', ..label.toList, ']', '(', ..url.toList, ')']
  | Link label (ToNote name) => ['[', ..label.toList, ']', '[', ..name.toList, ']']

theorem untilSplits ∀ (mark: Char) (chars inside after: List Char)
    (h: until mark chars = Some (inside, after)):
    inside ++ [mark, ..after] = chars :=
  match chars with
    | [c, ..rest] =>
      match same: c == mark with
        | True => rewrite same.read then cases
        | False =>
          match found: until mark rest with
            | Some (within, left) =>
              let splits := untilSplits mark rest within left found
              rewrite <- splits then cases

theorem enclosedSplits ∀ (mark: Char) (make: Text → Inline) (chars: List Char) (piece: Inline) (after: List Char)
    (h: enclosed mark make chars = Some (piece, after)):
    ∃ (inside: List Char) => piece = make (Text.fromList inside) ∧ inside ++ [mark, ..after] = chars :=
  match found: until mark chars with
    | Some (inside, left) =>
      let splits := untilSplits mark chars inside left found
      (inside, cases, cases)

theorem markupSource ∀ (chars: List Char) (piece: Inline) (after: List Char)
    (h: markup chars = Some (piece, after)):
    piece.source ++ after = chars :=
  match chars with
    | ['*', ..rest] =>
      match spaced: rest.head == Some ' ' with
        | False =>
          let (inside, made, splits) := enclosedSplits '*' Emphasis rest piece after h
          rewrite made, <- splits, List.appendAssoc inside ['*'] after
    | ['`', ..rest] =>
      let (inside, made, splits) := enclosedSplits '`' Snippet rest piece after h
      rewrite made, <- splits, List.appendAssoc inside ['`'] after
    | ['[', ..rest] => linkSource rest piece after h

theorem linkSource ∀ (chars: List Char) (piece: Inline) (after: List Char)
    (h: link chars = Some (piece, after)):
    piece.source ++ after = ['[', ..chars] :=
  match found: until ']' chars with
    | Some (label, ['(', ..more]) =>
      let first := untilSplits ']' chars label ['(', ..more] found
      let (url, made, second) := enclosedSplits ')' _ more piece after h
      rewrite made, <- first, <- second, List.appendAssoc label _ after, List.appendAssoc url [')'] after
    | Some (label, ['[', ..more]) =>
      let first := untilSplits ']' chars label ['[', ..more] found
      let (name, made, second) := enclosedSplits ']' _ more piece after h
      rewrite made, <- first, <- second, List.appendAssoc label _ after, List.appendAssoc name [']'] after

theorem flushSource ∀ (plain: List Char): (flush plain).flatMap Inline.source = plain.reverse := match plain with
  | [] => byComputing
  | [c, ..rest] => List.appendNil [c, ..rest].reverse

theorem inlinesSource ∀ (plain chars: List Char):
    (inlinesFrom plain chars).flatMap Inline.source = plain.reverse ++ chars :=
  match induct (inlinesFrom plain chars) with
    | eq1 plain => rewrite flushSource plain, List.appendNil plain.reverse
    | eq2Alt1 plain c rest piece after found ih =>
      rewrite List.flatMapAppend Inline.source (flush plain) [piece, ..inlinesFrom [] after],
          flushSource plain,
          <- markupSource [c, ..rest] piece after found,
          ih
    | eq2None plain c rest found ih => rewrite ih, List.reverseCons c plain, List.appendAssoc plain.reverse [c] rest

--| A line can be put together again from the pieces it was read as: no
--| character of it is lost, and none changes its place.
theorem lineIsKept ∀ (text: Text): (inlines text).flatMap Inline.source = text.toList := inlinesSource [] text.toList

--| The words that a reader of the page sees of a paragraph are those of its
--| lines, in order, a line break between two lines.
theorem paragraphIsShown ∀ (lines: List Line) (number: Nat):
    ((Paragraph lines).html number).words = (lines.map .shown).joinWith "\n" :=
  linesAreShown lines

theorem wordsAppend ∀ (first second: List Html):
    Html.allWords (first ++ second) = Html.allWords first ++ Html.allWords second :=
  match first with
    | [] => byComputing
    | [html, ..rest] => rewrite wordsAppend rest second, textAppendAssoc html.words (Html.allWords rest) _

theorem textAppendAssoc ∀ (first second third: Text): (first ++ second) ++ third = first ++ (second ++ third) :=
  sameCharacters _ _ (List.appendAssoc first.toList second.toList third.toList)

theorem linesAreShown ∀ (lines: List Line): Html.allWords (linesHtml lines) = (lines.map .shown).joinWith "\n" :=
  match lines with
    | [] => byComputing
    | [last] => rewrite Text.joinWithSingle last.shown _ then wordsOfParts last.parts
    | [line, next, ..rest] =>
      rewrite wordsAppend line.html [Shown "\n", ..linesHtml [next, ..rest]],
          wordsOfParts line.parts,
          linesAreShown [next, ..rest],
          Text.joinWithConsNonEmpty line.shown ([next, ..rest].map .shown) "\n" auto

-- A line without marks is one piece of plain text.
theorem unmarkedFrom ∀ (chars plain: List Char)
    (none: ∀ (mark ∈ ['*', '`', '[']) => mark ∉ chars):
    inlinesFrom plain chars = flush (chars.reverse ++ plain) :=
  match chars with
    | [] => byComputing
    | [c, ..rest] =>
      let noMarkup: markup [c, ..rest] = None := match c with
        | '*' => Void.impossible (none '*' auto (Inl byComputing))
        | '`' => Void.impossible (none '`' auto (Inl byComputing))
        | '[' => Void.impossible (none '[' auto (Inl byComputing))
        | _ => byComputing
      let later := unmarkedFrom rest [c, ..plain] (mark isMark found => none mark isMark (Inr found))
      rewrite inlinesFrom.eq2.none plain c rest noMarkup,
          later,
          List.reverseCons c rest,
          List.appendAssoc rest.reverse [c] plain

--| A line without `*`, backtick or `[` is shown as it is written.
theorem unmarkedLineIsShown ∀ (text: Text) (number: Nat)
    (none: ∀ (mark ∈ ['*', '`', '[']) => mark ∉ text.toList):
    ({ number, parts = inlines text }: Line).shown = text :=
  let whole: inlines text = flush text.toList.reverse :=
    rewrite unmarkedFrom text.toList [] none, List.appendNil text.toList.reverse
  rewrite whole, flushShown text.toList.reverse number, List.reverseReverse text.toList, Text.fromToList text

theorem flushShown ∀ (plain: List Char) (number: Nat):
    ({ number, parts = flush plain }: Line).shown = Text.fromList plain.reverse :=
  match plain with
    | [] => byComputing
    | [c, ..rest] => Text.joinWithSingle (Text.fromList [c, ..rest].reverse) ""
