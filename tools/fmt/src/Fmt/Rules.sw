--| The rules for the slices' constructs (docs/proposals/
--| self-hosted-fmt-proof-plan.md §1.2): how a declaration of the tidied
--| tree becomes a layout document (`Std.Doc`), ported from
--| `crates/fmt/src/printer/rules.rs` function by function for the parts
--| slice 1 meets: `decl` and `header` for `def name: T := e`, `body_after`,
--| `app` with `last_argument` and `fill_call`, `chain` for `Binary` and
--| `Arrow`, `paren`, `comma_bracket` for tuples and lists, and `join` for
--| `Prefix`, with `el`, `leaf`, `leading` and `trailing` for comments;
--| for slice 2's binders, `header` with `premises`, `lambda_both` and
--| `quantifier`; for slice 3's layout, `block`, `let_line`, `sequence`,
--| `if_`, `alternatives` and `arm`; for slice 4a, `join` for
--| `FieldAccess`; for slice 5a, `decl` for `test` and for a definition's
--| arms, `import` and `join` for `namespace`; for slice 4c,
--| `comma_bracket` with brace edges for records and record patterns, and
--| `join` for membership, spreads and a record's fields; for slice 6a,
--| `rewrite`, `comma_bracket` for `repeatedly`'s rules, `calc` and
--| `calc_step`, `chain` for `↔`, and `join` for facts and `cases then`.
--|
--| The Rust rules read a token's neighbours by its index in the file.
--| Here what a rule needs of a token's surroundings travels down the tree
--| as an `Around`: whether the code before it ends its line with a comment,
--| whether an enclosing element already printed its own-line comments,
--| whether it starts an item of a comma bracket, and the number of tokens
--| before it in the declaration, which gives each `IdGroup` and each
--| `Mark` a key of its own as the Rust token index does.
--|
--| A node outside the slices prints as nothing: the caller asks `within5a`
--| (or an earlier slice's test) first (`Fmt.Slice5a`).

namespace Fmt
import Std (Bool, Doc, List, Nat, Option, Text)
import Std.Doc (..)
import Syntax (
  Arm,
  BindingKind,
  Comments,
  DefKind,
  Expr,
  FieldPattern,
  FieldsPattern,
  Guard,
  Header,
  Imported,
  ImportItem,
  InfixKind,
  Let,
  Note,
  Param,
  Pattern,
  CalcStep,
  RewriteRule,
  Row,
  RuleSet,
  Rules,
  Scrutinee,
  Statement,
  Tok,
  Word
)

--| What a rule needs to know of where a token or element stands.
type Around = {
  --| The code before it, closers aside, ends its line with a comment
  --| (`ends_line_with_comment_before`).
  before: Bool,
  --| Its first token's own-line comments are printed by an enclosing
  --| element, or by the file for a declaration's first token (`hoisted`,
  --| `file_comments`).
  hoisted: Bool,
  --| It starts an item of a comma bracket, where an author's blank line
  --| above it is kept (`keep_blank`, E4).
  item: Bool,
  --| The tokens before it in the declaration, commas not counted.
  at: Nat,
  --| What it stands inside, which its parts pass on to theirs.
  site: Site
}

--| What an element stands inside.
type Site = {
  --| An alternative of a `match` (or it is the `match` an operator
  --| continues), where a `match` with one arm puts it on a line of its
  --| own (`arm_depth`).
  arm: Bool,
  --| A declaration's header (`in_header`).
  inHeader: Bool,
  --| Where its lines go.
  place: BlockPlace
}

--| Where the lines go that an element breaks into, against the column of
--| the block it stands in (`BlockPlace`): a line at that column or left of it
--| ends what the parser is reading, and a deeper one may start a block.
type BlockPlace =
  --| At the block's column: a body, or what ends one on its line.
  | AtBlock
  --| The same, in brackets.
  | InParen
  --| Deeper: a call's argument, an operand, a header.
  | Deeper

--| A declaration's header, before the `:=`.
def Site.header: Site := { arm = False, inHeader = True, place = Deeper }

--| The same inside an alternative.
def Site.inArm (site: Site): Site := { site | arm = True }

--| The same outside any alternative.
def Site.outsideArms (site: Site): Site := { site | arm = False }

--| A declaration's body: the lines of a block.
def Site.body: Site := { arm = False, inHeader = False, place = AtBlock }

--| Where an element's parts put their lines, for an element at this place:
--| a form that ends in an element of its own (`Expr.opensRight`) puts them
--| where it stands itself, any other deeper.
def BlockPlace.into (place: BlockPlace): Expr → BlockPlace
  | Paren _ inner _ =>
    (match place with
      | AtBlock => InParen
      | _ => place).into inner
  | Prefix _ operand => place.into operand
  | Binding _ _ _ _ _ |
      LetIn _ _ _ |
      If _ _ _ _ _ _ _ |
      Match _ _ _ _ |
      Rewrite _ _ _ _ |
      Calc _ _ _ |
      Cases _ _ _ |
      Walk _ _ _ => place
  | Block _ _ _ => AtBlock
  | _ => Deeper

--| The element's surroundings, with the place its parts put their lines.
def Around.into (around: Around) (expr: Expr): Around := around.placed (around.site.place.into expr)

def Around.placed (around: Around) (place: BlockPlace): Around := { around | site = { around.site | place } }

--| The surroundings inside brackets: no arm of an enclosing `match` can come before they close, so a
--| `match` there may keep its one arm on its line (`paren`, S20).
def Around.inBrackets (around: Around): Around := { around | site = around.site.outsideArms }

--| The surroundings of a declaration's body.
def Around.body (around: Around) (value: Expr): Around := { around | site = { Site.body | place = AtBlock.into value } }

--| A later child of an element, `skipped` tokens after the element's
--| first: none of the first token's facts carry to it.
def Around.next (around: Around) (before: Bool) (skipped: Nat): Around :=
  { before, hoisted = False, item = False, at = around.at + skipped, site = around.site }

--| A token with no comments: what a node outside the slice starts with.
def Word.none: Word := { text = "", comments = { above = [], after = None, blankBefore = False } }

--| A fixed token, held in the tree as its comments only.
def fixedWord (text: Text) (comments: Comments): Word := { text, comments }

def Word.trails (word: Word): Bool := word.comments.after.isSome

def Word.noted (word: Word): Bool := !word.comments.above.isEmpty

def isCloserText (text: Text): Bool := text == ")" || text == "]" || text == "}"

--| A token's text: a closer or comma is a `Closing`, which stays on its
--| line before a waiting trailing comment, as Rust's engine treats a text
--| of only closers and commas.
def piece (text: Text): Doc := if isCloserText text || text == "," then Closing text else Doc.text text

-- Tokens and their comments.

--| The comment after the token on its line (`trailing`).
def Word.trailing (word: Word): List Doc := match word.comments.after with
  | Some comment => [LineSuffix comment]
  | None => []

--| Own-line comments before a closer, at its items' indentation (S40).
def closerNotes: List Note → List Doc
  | [] => []
  | [note, ..rest] => (if note.blankBefore then [Blank] else []) ++ [Doc.text note.text] ++ laterCloserNotes rest

def laterCloserNotes (notes: List Note): List Doc := notes.foldRight [] (note later =>
  [HardLine] ++ (if note.blankBefore then [Blank] else []) ++ [Doc.text note.text] ++ later)

--| Own-line comments, each on its line, with the blank lines above them.
def notesAbove (notes: List Note): List Doc := notes.foldRight [] (note later =>
  (if note.blankBefore then [Blank] else []) ++ [Doc.text note.text, HardLine] ++ later)

--| Own-line comments and kept blank lines before a token (`leading`).
--| `key` is its bracket pair's, for a closer. An item's blank line with
--| no comments above breaks the separator before it (`BreakParent`), so
--| its `LineStart` writes nothing; it is there for `Lays`, which doesn't
--| follow modes and would otherwise lay the separator as a space too,
--| with no blank line (`Doc.Proofs.blankAfterLineExample`).
def Word.leading (word: Word) (around: Around) (key: Nat): List Doc :=
  let comments := word.comments
  if around.hoisted then []
  else if comments.above.isEmpty then
    (if around.item && comments.blankBefore then [BreakParent, LineStart, Blank] else [])
  else if isCloserText word.text then
    [BreakParent, Nest 2 (Doc.concat [LineStartHere, ..closerNotes comments.above]), CloserLine key]
  else [BreakParent, LineStart, ..notesAbove comments.above] ++ (if comments.blankBefore then [Blank] else [])

--| A token on its own (`leaf`). A closer after code that ends its line
--| with a comment, and with a comment of its own, keeps a line of its own
--| (S39): printed before the waiting comment, it would leave two comments
--| on one line. That line is left of the lines inside its brackets, as
--| after own-line comments: at the indentation in force, which a
--| declaration's type shares with its contents, the closer would read as
--| their block's next line (SW-3962).
def Word.leaf (word: Word) (around: Around) (key: Nat): Doc :=
  let ownLine := isCloserText word.text && !word.noted && around.before && word.trails
  Doc.concat
    (word.leading around key ++ (if ownLine then [CloserLine key] else []) ++ [piece word.text] ++ word.trailing)

--| An opening bracket: with a `Mark` when its closer may take a line of
--| its own (own-line comments before it, or a comment after it), which
--| may then go back to this line's indentation.
def Word.opening (word: Word) (around: Around) (closer: Word): Doc :=
  let mark := if closer.noted || closer.trails then [Mark around.at] else []
  Doc.concat (word.leading around around.at ++ mark ++ [piece word.text] ++ word.trailing)

-- What rules read of an expression's tokens.

--| The expression's tokens in order, commas left out.
def Expr.words: Expr → List Word
  | Atom _ word => [word]
  | Paren open inner close => [open, ..inner.words] ++ [close]
  | Tuple open items _ close | ListOf open items _ close => [open, ..itemsWords items] ++ [close]
  | App head arguments => head.words ++ itemsWords arguments
  | Infix _ left operator right => left.words ++ [operator, ..right.words]
  | Prefix operator operand => [operator, ..operand.words]
  | Binding _ keyword params arrow body => optionWords keyword ++ paramsWords params ++ [arrow, ..body.words]
  | Effect row result => rowWords row ++ result.words
  | If keyword _ condition thenKeyword whenTrue elseKeyword whenFalse =>
    [keyword, ..condition.words] ++ [thenKeyword, ..whenTrue.words] ++ [elseKeyword, ..whenFalse.words]
  | Match keyword scrutinees withKeyword arms =>
    [keyword, ..scrutineesWords scrutinees] ++ [withKeyword, ..armsWords arms]
  | Block first rest result => first.words ++ statementsWords rest ++ result.words
  | LetIn binding semicolon body => letWords binding ++ [fixedWord ";" semicolon, ..body.words]
  | FieldAccess (Some target) dot field => target.words ++ [dot, field]
  | NamedArg open name colonEq value close => [open, name, colonEq, ..value.words] ++ [close]
  | Annotation open value colon annotation close => [open, ..value.words] ++ [colon, ..annotation.words] ++ [close]
  | Spread dots list => [dots, ..list.words]
  | Record open base fields _ close => [open, ..baseWords base] ++ itemsWords fields ++ [close]
  | RecordField name equals value => [name, equals, ..value.words]
  | CtorFields ctor record => ctor.words ++ record.words
  | Rewrite keyword rules target body =>
    [fixedWord "rewrite" keyword, ..rules.words] ++ afterWords "at" target ++ afterWords "then" body
  | Facts _ keyword facts => [keyword, ..facts.words]
  | Cases keyword targets body => [fixedWord "cases" keyword, ..targets] ++ afterWords "then" body
  | Walk keyword items body => [fixedWord "byWalking" keyword, ..items.words] ++ afterWords "then" body
  | Calc keyword first steps => [fixedWord "calc" keyword, ..first.words] ++ stepsWords steps
  | _ => []

--| An update's record and its `|`.
def baseWords: Option (Expr, Word) → List Word
  | Some (record, bar) => record.words ++ [bar]
  | None => []

def scrutineesWords: List Scrutinee → List Word
  | [] => []
  | [{ value, .. }, ..rest] => value.words ++ scrutineesWords rest

def armsWords: List Arm → List Word
  | [] => []
  | [arm, ..rest] => arm.words ++ armsWords rest

--| An arm's tokens: `|`, the patterns', the guard's, `=>`, the body's.
def Arm.words (arm: Arm): List Word := match arm with
  | { bar, patterns, guard, body } => [bar, ..patternsWords patterns] ++ guardWords guard ++ armBodyWords body

def guardWords: Option Guard → List Word
  | Some { keyword, condition, .. } => [keyword, ..condition.words]
  | None => []

def armBodyWords: Option (Word, Expr) → List Word
  | Some (arrow, body) => [arrow, ..body.words]
  | None => []

def Pattern.words: Pattern → List Word
  | PatternWord _ word => [word]
  | PatternCtor name arguments => [name, ..patternsWords arguments]
  | PatternParen open inner close => [open, ..inner.words] ++ [close]
  | PatternTuple open items _ close => [open, ..patternsWords items] ++ [close]
  | PatternList open items _ tail close => [open, ..patternsWords items] ++ tailWords tail ++ [close]
  | PatternAbsurd open close => [open, close]
  | PatternRecord fields => fields.words
  | PatternCtorFields name fields => [name, ..fields.words]
  | _ => []

--| A record pattern's tokens: `{`, the fields', `..`, `}`.
def FieldsPattern.words (fields: FieldsPattern): List Word := match fields with
  | { open, fields, rest, close, .. } => [open, ..fieldPatternsWords fields] ++ optionWords rest ++ [close]

def fieldPatternsWords: List FieldPattern → List Word
  | [] => []
  | [field, ..rest] => field.words ++ fieldPatternsWords rest

--| `x`, or `x`, `=` and the pattern's.
def FieldPattern.words (field: FieldPattern): List Word := match field with
  | { name, value = Some (equals, pattern) } => [name, equals, ..pattern.words]
  | { name, value = None } => [name]

--| A list pattern's `..rest`.
def tailWords: Option (Word, Pattern) → List Word
  | Some (dots, rest) => [dots, ..rest.words]
  | None => []

def patternsWords: List Pattern → List Word
  | [] => []
  | [pattern, ..rest] => pattern.words ++ patternsWords rest

def Statement.words: Statement → List Word
  | LetStatement binding => letWords binding
  | ExprStatement value => value.words
  | _ => []

def statementsWords: List Statement → List Word
  | [] => []
  | [statement, ..rest] => statement.words ++ statementsWords rest

--| A `let`'s tokens: `let`, the pattern's, `:` and the type's, `:=`, the
--| value's.
def letWords (binding: Let): List Word := match binding with
  | { keyword, pattern, annotation, colonEq, value } =>
    [fixedWord "let" keyword, ..pattern.words] ++ annotationWords annotation ++ [fixedWord ":=" colonEq, ..value.words]

def annotationWords: Option (Comments, Expr) → List Word
  | Some (colon, annotation) => [fixedWord ":" colon, ..annotation.words]
  | None => []

def itemsWords: List Expr → List Word
  | [] => []
  | [item, ..rest] => item.words ++ itemsWords rest

def optionWords: Option Word → List Word
  | Some word => [word]
  | None => []

def paramsWords: List Param → List Word
  | [] => []
  | [NameParam word, ..rest] | [PatternParam (PatternWord _ word), ..rest] => [word, ..paramsWords rest]
  | [Grouped group, ..rest] => groupWords group ++ paramsWords rest
  | [_, ..rest] => paramsWords rest

--| A group's brackets, as tokens.
def groupOpen (group: Syntax.Group): Word := fixedWord (if group.implicit then "[" else "(") group.open

def groupClose (group: Syntax.Group): Word := fixedWord (if group.implicit then "]" else ")") group.close

def groupColon (group: Syntax.Group): Word := fixedWord ":" (group.colon.getOrElse Comments.none)

--| A parameter group's tokens: `(`, the names, `:`, the type's, `)`.
def groupWords (group: Syntax.Group): List Word := match group with
  | { annotation = Some annotation, .. } =>
    [groupOpen group, ..group.names] ++ [groupColon group, ..annotation.words] ++ [groupClose group]
  | { annotation = None, .. } => [groupOpen group, ..group.names] ++ [groupClose group]

def groupsWords (groups: List Syntax.Group): List Word := groups.flatMap groupWords

--| An ability row's tokens: `{`, the abilities, `}`.
def rowWords (row: Row): List Word := match row with
  | { open, abilities, variable, close } =>
    [fixedWord "{" open, ..itemsWords abilities]
      ++ (match variable with
        | Some (bar, name) => [fixedWord "|" bar, name]
        | None => [])
      ++ [fixedWord "}" close]

def Expr.size (expr: Expr): Nat := expr.words.length

def Expr.firstWord (expr: Expr): Word := expr.words.headOr Word.none

--| Whether a comment ends the element's line: on its last token, or on a
--| closer after it (`ends_with_comment`, `comment_at_end`).
def Expr.trails (expr: Expr): Bool := trailsBack expr.words.reverse

def trailsBack: List Word → Bool
  | [] => False
  | [word, ..rest] => word.trails || (isCloserText word.text && trailsBack rest)

--| Whether a comment ends a line inside the element, with code after it
--| (`holds_trailing_comment`): any trailing comment but the one ending its
--| line.
def Expr.holdsTrailingComment (expr: Expr): Bool :=
  let count := expr.words.filter Word.trails |> .length
  count > (if expr.trails then 1 else 0)

--| Whether a comment is anywhere in the element: above one of its tokens or
--| after one (`holds_comment`).
def Expr.holdsComment (expr: Expr): Bool := expr.words.any (word => word.noted || word.trails)

--| Whether own-line comments come before the element (`has_leading`).
def Expr.noted (expr: Expr): Bool := expr.firstWord.noted

-- Elements.

--| An element (`el`): a token as a leaf; a node by its rule (`node`),
--| given the node's parts so every call goes to a smaller tree.
def Expr.el (expr: Expr) (around: Around): Doc :=
  let inside := { around | hoisted = True }
  match expr with
    | Atom _ word => word.leaf around around.at
    | Paren open inner close => expr.framed around (parenDoc open inner close inside.inBrackets)
    | Tuple open items _ close => expr.framed around (commaBracket (list := False) open items close inside)
    | ListOf open items _ close => expr.framed around (commaBracket (list := True) open items close inside)
    | App head arguments => expr.framed around (appDocs head arguments inside).doc
    | Infix InfixBinary left operator right | Infix InfixArrow left operator right =>
      expr.framed around (chain expr.chainLevel left operator right inside)
    | Prefix operator operand =>
      expr.framed around
        (Doc.concat [
          operator.leaf inside around.at,
          prefixGap operator operand,
          operand.el (around.next operator.trails 1)
        ])
    | FieldAccess (Some target) dot field =>
      let size := target.size
      expr.framed around
        (Doc.concat [
          target.el inside,
          dot.leaf (around.next target.trails size) (around.at + size),
          field.leaf (around.next False (size + 1)) (around.at + size + 1)
        ])
    | NamedArg open name colonEq value close => expr.framed around (namedArgDoc open name colonEq value close inside)
    | Annotation open value colon annotation close =>
      expr.framed around (annotationDoc open value colon annotation close inside)
    | Spread dots list =>
      expr.framed around (Doc.concat [dots.leaf inside around.at, list.el (around.next dots.trails 1)])
    | Record open base fields _ close => expr.framed around (Doc.group (recordContent open base fields close inside))
    | RecordField name equals value => expr.framed around (recordFieldDoc name equals value inside)
    | CtorFields ctor record =>
      expr.framed around (Doc.concat [ctor.el inside, Doc.text " ", record.el (around.next ctor.trails ctor.size)])
    | Facts _ keyword facts =>
      expr.framed around
        (Doc.concat [keyword.leaf inside around.at, Doc.text " ", facts.el (around.next keyword.trails 1)])
    | _ => expr.openEl False around

--| An element at the end of another, before the `;` of the expression `let` whose value ends there if `semi`.
def Expr.endEl (expr: Expr) (semi: Bool) (around: Around): Doc :=
  let placed := around.into expr
  if semi && expr.opensRight then expr.openEl True placed else expr.el placed

--| Whether the form ends in an element of its own, not in a token: one that takes in everything to its right.
def Expr.opensRight: Expr → Bool := matches
  | Binding _ _ _ _ _ |
    Effect _ _ |
    Block _ _ _ |
    LetIn _ _ _ |
    If _ _ _ _ _ _ _ |
    Match _ _ _ _ |
    Infix _ _ _ _ |
    Prefix _ _ |
    Rewrite _ _ _ _ |
    Cases _ _ _ |
    Walk _ _ _ |
    Calc _ _ _

--| A form that ends in an element of its own (`el`). `semi` says the `;` of an expression `let` follows, whose value
--| ends here (`before_semi`): then nothing at the form's end starts a line that wasn't a block already, since the
--| parser would read a block there, and the `;` as a sequence's inside it (SW-8952). Without a `;`, `Expr.el` prints
--| the chains and signs of slice 1 itself.
def Expr.openEl (expr: Expr) (semi: Bool) (around: Around): Doc :=
  let inside := { around | hoisted = True }
  match expr with
    | Binding BindsLambda keyword params arrow body =>
      let start := match keyword with
        | Some word => around.next word.trails 1
        | None => inside
      let (flat, _) := lambdaBoth params arrow body semi start
      let keywordDoc := match keyword with
        | Some word => [word.leaf around around.at, Doc.text " "]
        | None => []
      expr.framed around (Doc.concat (keywordDoc ++ [flat]))
    | Binding BindsForall (Some keyword) params arrow body =>
      expr.framed around (quantifier (existential := False) keyword params arrow body semi inside)
    | Binding BindsExists (Some keyword) params arrow body =>
      expr.framed around (quantifier (existential := True) keyword params arrow body semi inside)
    | Effect row result => expr.framed around (effectDoc row result inside)
    | Block first rest result => expr.framed around (blockDoc first rest result semi inside)
    | LetIn binding semicolon body => expr.framed around (letInDoc binding semicolon body semi inside)
    | If keyword None condition thenKeyword whenTrue elseKeyword whenFalse =>
      expr.framed around (ifDoc keyword condition thenKeyword whenTrue elseKeyword whenFalse semi inside)
    | Match keyword scrutinees withKeyword arms =>
      expr.framed around (matchParts keyword scrutinees withKeyword arms semi inside).doc
    | Infix InfixBinary left operator right | Infix InfixArrow left operator right =>
      let level := expr.chainLevel
      expr.framed around (chainOf (left.opensArms level) (linksBeforeSemi level True left operator right inside))
    | Infix InfixIff left operator right =>
      let links :=
        if semi then linksBeforeSemi None True left operator right inside
        else chainLinks None True left operator right inside
      expr.framed around (chainOf (left.opensArms None) links)
    | Infix InfixMembership left operator right => expr.framed around (membershipDoc left operator right semi inside)
    | Prefix operator operand =>
      expr.framed around
        (Doc.concat [
          operator.leaf inside around.at,
          prefixGap operator operand,
          operand.endEl semi (around.next operator.trails 1)
        ])
    | Rewrite keyword rules target body => expr.framed around (rewriteDoc keyword rules target body semi inside)
    | Calc keyword first steps => expr.framed around (calcDoc keyword first steps semi inside)
    | Cases keyword targets body =>
      let casesWord := fixedWord "cases" keyword
      expr.framed around (Doc.concat [casesWord.leaf inside around.at, ..casesRest around casesWord targets body semi])
    | Walk keyword items body =>
      let walkWord := fixedWord "byWalking" keyword
      expr.framed around
        (Doc.concat [
          walkWord.leaf inside around.at,
          Doc.text " ",
          items.el (around.next walkWord.trails 1),
          ..walkThenDocs body semi (around.next items.trails (1 + items.size))
        ])
    | _ => Nothing

--| What follows the word `last` of a `cases`, which stands at `around`: the names to split after it, a comma after
--| each but the last, then the `then` and body if there (`join`).
def casesRest (around: Around) (last: Word) (targets: List Word) (body: Option (Comments, Expr)) (semi: Bool):
    List Doc :=
  let next := around.next last.trails 1
  match targets with
    | [] => walkThenDocs body semi next
    | [word] => [Doc.text " ", word.leaf next next.at, ..casesRest next word [] body semi]
    | [word, ..rest] => [Doc.text " ", word.leaf next next.at, Closing ",", ..casesRest next word rest body semi]

--| A walk's `then` and body, if there, after its items (`join`); `around` is where the `then` stands.
def walkThenDocs (body: Option (Comments, Expr)) (semi: Bool) (around: Around): List Doc := match body with
  | Some (comments, value) =>
    let thenWord := fixedWord "then" comments
    [Doc.text " ", thenWord.leaf around around.at, value.endAfter semi (around.next thenWord.trails 1)]
  | None => []

--| A node's document with its first token's own-line comments before it,
--| displaced as `Word.displaces` says.
def Expr.framed (expr: Expr) (around: Around) (doc: Doc): Doc := framedBy expr.firstWord around doc

--| Whether a node starting with `first` is displaced: its first line is
--| put below where its construct would by own-line comments above it, by
--| a blank line kept before it as an item (both start a line, at a column
--| that may be right of the indentation), or by a comment waiting before it.
--| Printed, a kept blank line always follows a line break, where
--| `Displaced` lays at the indentation as the node alone does.
def Word.displaces (first: Word) (around: Around): Bool :=
  first.noted || (around.item && first.comments.blankBefore) || around.before

def framedBy (first: Word) (around: Around) (doc: Doc): Doc :=
  let placed := if first.displaces around then Displaced doc else doc
  Doc.concat [Doc.concat (first.leading around around.at), placed]

-- Binders.

--| A parameter of a lambda or quantifier: a name, `_`, or a group.
def Param.el (param: Param) (around: Around): Doc := match param with
  | NameParam word | PatternParam (PatternWord _ word) => word.leaf around around.at
  | Grouped group => groupDoc group around
  | _ => Nothing

--| The docs of parameters, each standing after the one before it.
def paramDocs (around: Around): List Param → List Doc
  | [] => []
  | [param, ..rest] =>
    let words := paramsWords [param]
    [param.el around, ..paramDocs (around.next (trailsBack words.reverse) words.length) rest]

--| A parameter group (Rust's `Param` or `LambdaParam`, printed by `join`):
--| `(x y: A)` or `[a: Type]`, nothing inside the brackets, `:` against the
--| last name.
def groupDoc (group: Syntax.Group) (around: Around): Doc := match group with
  | { annotation = Some annotation, names, .. } =>
    let open := groupOpen group
    let close := groupClose group
    let colon := groupColon group
    let count := names.length
    let lastName := names.reverse.headOr open
    let doc := Doc.concat [
      open.opening { around | hoisted = True } close,
      spaced (nameDocs around.site open.trails (around.at + 1) names),
      colon.leaf (around.next lastName.trails (1 + count)) (around.at + 1 + count),
      Doc.text " ",
      annotation.el (around.next colon.trails (2 + count)),
      close.leaf (around.next annotation.trails (2 + count + annotation.size)) around.at
    ]
    framedBy open around doc
  | _ => Nothing

def nameDocs (site: Site) (before: Bool) (at: Nat): List Word → List Doc
  | [] => []
  | [name, ..rest] =>
    [name.leaf { before, hoisted = False, item = False, at, site } at, ..nameDocs site name.trails (at + 1) rest]

def paramTrails (param: Param): Bool := trailsBack (paramsWords [param]).reverse

def paramNoted (param: Param): Bool := (paramsWords [param]).headOr Word.none |> .noted

--| A lambda (`lambda_both`, S30), and the same lambda opened downwards for
--| a hug or the `:=` line (S23, D3568): the body after `=>` if it fits,
--| else below at 2. Only the first breaks its parameters, filling lines
--| at 4 like a header's (S22), when no comment sits among them. A lambda
--| just before a `;` (`semi`, an expression `let`'s value) keeps its body
--| after `=>`, unless it is a block already: a body starting a line would
--| be a block, which the `;` would end.
def lambdaBoth (params: List Param) (arrow: Word) (body: Expr) (semi: Bool) (around: Around): (Doc, Doc) :=
  let docs := paramDocs around params
  let words := paramsWords params
  let size := words.length
  let arrowDoc := arrow.leaf (around.next (trailsBack words.reverse) size) (around.at + size)
  let bodyDoc := body.endEl semi (around.next arrow.trails (size + 1))
  let items := docs ++ [arrowDoc]
  let head := spaced items
  let commented := (params.drop 1 |> .any paramNoted) || params.any paramTrails || arrow.noted
  let filled := if params.length < 2 || commented then head else Nest 4 (Fill items)
  if semi && !body.isBlock then
    let doc := Doc.concat [head, Doc.text " ", bodyDoc]
    (doc, doc)
  else
    (
      Doc.group (Doc.concat [filled, Nest 2 (Doc.concat [Line, bodyDoc])]),
      Doc.concat [Flatten head, Nest 2 (Doc.concat [HardLine, bodyDoc])]
    )

--| `∀ binders => body` and `∃ binders => body` (`quantifier`, S28): the
--| body after `=>` if it fits, else breaking from there, else below at 2.
--| An `∃`'s binders never break. Before a `;` (`semi`) the body never goes below.
def quantifier (existential: Bool) (keyword: Word) (params: List Param) (arrow: Word) (body: Expr)
    (semi: Bool) (around: Around):
    Doc :=
  let words := paramsWords params
  let size := words.length
  let docs := paramDocs (around.next keyword.trails 1) params
  let arrowDoc := arrow.leaf (around.next (trailsBack (words.reverse ++ [keyword])) (1 + size)) (around.at + 1 + size)
  let bodyDoc := body.endEl semi (around.next arrow.trails (2 + size))
  let joined := spaced ([keyword.leaf around around.at, ..docs] ++ [arrowDoc])
  let head := if existential then Flatten joined else joined
  let below := Doc.concat [head, Nest 2 (Doc.concat [HardLine, bodyDoc])]
  if body.noted || (body.isBlock && !arrow.trails) then below
  else
    -- A block after a comment that ends the `=>` line goes right of a `;` that has a line of its own.
    let inline :=
      if semi && body.isBlock then Doc.concat [head, Nest 2 (Doc.concat [Doc.text " ", bodyDoc])]
      else Doc.concat [head, Doc.text " ", bodyDoc]
    Choice ([Flatten inline, inline] ++ (if semi then [] else [below]))

--| `{A, B} T` (Rust's `Effect` and `Row`, printed by `join`): nothing
--| inside the row's braces (D1037), a space after each comma and before
--| the type.
def effectDoc (row: Row) (result: Expr) (around: Around): Doc := match row with
  | { open, abilities, variable = None, close } =>
    let openWord := fixedWord "{" open
    let closeWord := fixedWord "}" close
    let size := (rowWords row).length
    let rowDoc :=
      Doc.concat
        ([openWord.opening around closeWord]
          ++ rowItems around.site openWord.trails (around.at + 1) abilities
          ++ [closeWord.leaf (around.next (trailsBack ((rowWords row).reverse.drop 1)) (size - 1)) around.at])
    Doc.concat [framedBy openWord around rowDoc, Doc.text " ", result.el (around.next closeWord.trails size)]
  | _ => Nothing

--| A row's abilities, a comma and a space between each two, as in
--| `scrutineeDocs`.
def rowItems (site: Site) (before: Bool) (at: Nat): List Expr → List Doc
  | [] => []
  | [item] => [item.el { before, hoisted = False, item = False, at, site }]
  | [item, ..rest] => [
    item.el { before, hoisted = False, item = False, at, site },
    Closing ",",
    Doc.text " ",
    ..rowItems site False (at + item.size) rest
  ]

--| `( … )` (`paren`): nothing between the brackets and what they hold. A
--| bracketed `if` keeps its `else` lines under the `if` (S19); a block opens
--| below the bracket at 2 (S17), since its lines go at the indentation in
--| force and after the bracket would sit left of its first.
def parenDoc (open: Word) (inner: Expr) (close: Word) (around: Around): Doc := Doc.concat [
  open.opening around close,
  parenInner inner (around.next open.trails 1),
  close.leaf (around.next inner.trails (1 + inner.size)) around.at
]

--| What stands between a `paren`'s brackets, `inner` standing where `innerAround` says.
def parenInner (inner: Expr) (innerAround: Around): Doc := match inner with
  | Block _ _ _ => Nest 2 (Doc.concat [HardLine, inner.el innerAround])
  | If _ _ _ _ _ _ _ => Align (inner.el innerAround)
  | _ => inner.el innerAround

-- Comma brackets.

--| A tuple or list (`comma_bracket`): flat if it fits, else broken.
def commaBracket (list: Bool) (open: Word) (items: List Expr) (close: Word) (around: Around): Doc :=
  Doc.group (bracketContent list open items close around)

--| Where an item stands: after the opener (`before` says whether that
--| ends its line with a comment), then after a comma. It is in brackets, so
--| in no alternative (`Around.inBrackets`).
def itemAround (site: Site) (before: Bool) (at: Nat): Around :=
  { before, hoisted = False, item = True, at, site = site.outsideArms }

--| Where a list's first item stands: `bare` (a list of only plain values)
--| makes it no item for blank lines, as its blank line would write nothing
--| mid-line when the list fills, yet still break the groups around it
--| (SW-3963).
def firstAround (bare: Bool) (site: Site) (before: Bool) (at: Nat): Around :=
  { itemAround site before at | item = !bare }

--| A plain value of a list that fills its lines (D3572).
def Expr.plainItem: Expr → Bool := matches
  | Atom kind word =>
    !word.noted && (kind == Lower || kind == Num || kind == Float || kind == Str || kind == CharLit || kind == Upper)

--| The parts of a tuple or list, not yet grouped (`comma_bracket_content`):
--| a list of only plain values fills its lines, the bracket staying on the
--| first (D3572); otherwise each item is on a line of its own at 2 when
--| broken. The last item has no comma after it (P2).
def bracketContent (list: Bool) (open: Word) (items: List Expr) (close: Word) (around: Around): Doc :=
  let whole := ListOf open items False close
  let closeAround := around.next whole.trailsBeforeClose (whole.size - 1)
  let closer := close.leaf closeAround around.at
  let prefix := open.opening around close
  let bare := list && items.all Expr.plainItem
  if items.isEmpty then Doc.concat [prefix, closer]
  else if list && !whole.holdsTrailingComment && items.all Expr.plainItem then
    Doc.concat [prefix, Nest 2 (Fill (cells bare around.site open.trails (around.at + 1) items)), closer]
  else
    let parts := [
      prefix,
      Nest 2 (Doc.concat (brokenItems bare around.site True open.trails (around.at + 1) items)),
      SoftLine,
      closer
    ]
    Doc.concat (if whole.holdsTrailingComment then parts ++ [BreakParent] else parts)

--| Whether the code before a bracket's closer, closers aside, ends its line
--| with a comment: what its last item ends with.
def Expr.trailsBeforeClose (expr: Expr): Bool := trailsBack (expr.words.reverse.drop 1)

--| A filled list's cells: each item with its comma. Each later cell stands after the item before it, as `brokenItems`
--| do (a filled list holds no comment before more code, so that item's trails are False).
def cells (bare: Bool) (site: Site) (before: Bool) (at: Nat): List Expr → List Doc
  | [] => []
  | [item] => [item.el (firstAround bare site before at)]
  | [item, ..rest] => [
    Doc.concat [item.el (firstAround bare site before at), Closing ","],
    ..cells False site item.trails (at + item.size) rest
  ]

--| A broken bracket's items: each starts a line, with its comma after it.
def brokenItems (bare: Bool) (site: Site) (first before: Bool) (at: Nat): List Expr → List Doc
  | [] => []
  | [item] => [if first then SoftLine else Line, item.el (firstAround bare site before at)]
  | [item, ..rest] => [
    if first then SoftLine else Line,
    item.el (firstAround bare site before at),
    Closing ",",
    ..brokenItems (bare := False) site (first := False) item.trails (at + item.size) rest
  ]

-- Calls.

def optionList (option: Option Doc): List Doc := match option with
  | Some doc => [doc]
  | None => []

--| A call's document, and its hug if its last argument can hug (S23).
type Applied = { doc: Doc, hug: Option Doc }

--| A call's last argument and its hug, the same argument opening
--| downwards (`last_argument`): a tuple, a list, or a lambda or block in
--| brackets can hug.
def lastArgument (argument: Expr) (around: Around): (Doc, Option Doc) := match argument with
  | Tuple open items _ close => huggedBracket False open items close around
  | ListOf open items _ close => huggedBracket True open items close around
  | Paren open (Binding BindsLambda _ params arrow body) close => huggedLambda open params arrow body close around
  | Paren open (Block first rest result) close => huggedBlock open first rest result close around
  | Record open base fields _ close => huggedRecord open base fields close around
  | _ => (argument.el around, None)

--| `(x => body)` as a last argument: the lambda as it is, and opened,
--| its body below at 2.
def huggedLambda (open: Word) (params: List Param) (arrow: Word) (body: Expr) (close: Word) (around: Around):
    (Doc, Option Doc) :=
  let lambda := Binding BindsLambda None params arrow body
  let openDoc := open.opening { around | hoisted = True } close
  let closeDoc := close.leaf (around.next lambda.trails (1 + lambda.size)) around.at
  let (flat, opened) := lambdaBoth params arrow body False (around.inBrackets.next open.trails 1)
  (
    framedBy open around (Doc.concat [openDoc, flat, closeDoc]),
    Some (framedBy open around (Doc.concat [openDoc, opened, closeDoc]))
  )

--| `( block )` as a last argument: the block below the bracket at 2, the
--| same as it is and opened.
def huggedBlock (open: Word) (first: Statement) (rest: List Statement) (result: Expr) (close: Word) (around: Around):
    (Doc, Option Doc) :=
  let block := Block first rest result
  let inner := around.inBrackets.next open.trails 1
  let doc :=
    framedBy open around
      (Doc.concat [
        open.opening { around | hoisted = True } close,
        Nest 2
          (Doc.concat [HardLine, block.framed inner (blockDoc first rest result False { inner | hoisted = True })]),
        close.leaf (around.next block.trails (1 + block.size)) around.at
      ])
  (doc, Some doc)

--| A tuple or list as a last argument: as it is, and opened. Framed as any node is, so a comment
--| that puts the bracket on a line of its own lays its items under it and its closer at its column.
def huggedBracket (list: Bool) (open: Word) (items: List Expr) (close: Word) (around: Around): (Doc, Option Doc) :=
  let content := bracketContent list open items close { around | hoisted = True }
  (framedBy open around (Group content content.forcesBreak), Some (framedBy open around (Group content True)))

--| Whether an argument may stay on the call's line when the others go
--| below (`simple`): a token, `[]`, a prefix operator on a token, or a
--| field of one of those (`x.f.g`).
def Expr.simple: Expr → Bool
  | Atom _ _ => True
  | FieldAccess (Some target) _ _ => target.simple
  | Tuple _ items _ _ | ListOf _ items _ _ => items.isEmpty
  | Prefix _ (Atom _ _) => True
  | _ => False

--| How many of the call's elements stay on its line when it breaks: the
--| function and the simple arguments right after it, up to one after a
--| comment (`keep`).
def keptFront (previous: Expr): List Expr → Nat
  | [] => 0
  | [argument, ..rest] => if argument.simple && !previous.trails then 1 + keptFront argument rest else 0

--| Whether a comment sits between the elements (`comment_between`).
def commentBetween (previous: Expr): List Expr → Bool
  | [] => False
  | [next, ..rest] => next.noted || previous.trails || commentBetween next rest

--| Docs on one line, a space between each two: between a call's elements
--| every gap in slice 1 is a space (`f (x)` included, D1039).
def spaced (docs: List Doc): Doc := Doc.joined docs (Doc.text " ")

--| The docs of all but the last argument, and the last's with its hug.
--| Each argument stands after the element before it.
def argumentDocs (site: Site) (previous: Expr) (at: Nat): List Expr → (List Doc, Option (Doc, Option Doc))
  | [] => ([], None)
  | [argument] =>
    ([], Some (lastArgument argument { before = previous.trails, hoisted = False, item = False, at, site }))
  | [argument, ..rest] =>
    let (docs, last) := argumentDocs site argument (at + argument.size) rest
    ([argument.el { before = previous.trails, hoisted = False, item = False, at, site }, ..docs], last)

--| A call (`app`, S23, D3567 (c)): on one line if it fits; else hugging its
--| last argument if that can and the line up to it fits; else the function
--| and its leading simple arguments on the line and each other argument on
--| its own line at 2. Plain arguments only (all simple) fill lines at 4
--| (D3569). The `IdGroup` of a filled front is keyed by the call's first
--| token, which no other call in the declaration starts with. A function
--| that is a `match` or lambda in brackets is outside what is filled (`appBeside`).
def appDocs (head: Expr) (arguments: List Expr) (around: Around): Applied :=
  let headDoc := head.el around
  let (front, last) := argumentDocs around.site head (around.at + head.size) arguments
  let (lastDoc, hug) := last.getOrElse (Nothing, None)
  let keep := 1 + keptFront head arguments
  (if head.isBracketedClauses then appBeside else appFrom)
    (around.at + 1)
    keep
    (commentBetween head arguments)
    (commentBetween head (arguments.take (keep - 1)))
    headDoc
    front
    lastDoc
    hug

--| `appDocs` from what it reads of the call's elements: `keep` of them stay on its line when it breaks, a comment
--| sits between the elements (`between`) or between those kept (`betweenFront`), and the documents of the function,
--| the arguments before the last, the last, and the last's hug. `id` keys the filled front's `IdGroup`.
def appFrom (id keep: Nat) (between betweenFront: Bool) (headDoc: Doc) (front: List Doc)
    (lastDoc: Doc) (hug: Option Doc):
    Applied :=
  let docs := [headDoc, ..front] ++ [lastDoc]
  let all := spaced docs
  if keep == docs.length then { doc = if between then all else Nest 4 (Fill docs), hug = None }
  else
    let hugged := hug.map (open => Doc.concat [Flatten (spaced [headDoc, ..front]), Doc.text " ", open])
    let fillFront := keep > 2 && !betweenFront
    let kept := docs.take keep
    let frontDoc := if fillFront then IdGroup id (Nest 4 (Fill kept)) False else spaced kept
    let rest := Doc.concat (docs.drop keep |> .concatMap (doc => [HardLine, doc]))
    let restDoc := if fillFront then IfBroken id (Nest 4 rest) (Nest 2 rest) else Nest 2 rest
    let options := [Flatten all] ++ optionList hugged ++ [Doc.concat [frontDoc, restDoc]]
    { doc = Choice options, hug = hugged }

--| Whether a call's function is laid out on its own, not with the arguments: something in brackets that lays clauses
--| (`Expr.laysClauses`), or a field or method of it (`(match x with …).f`).
def Expr.isBracketedClauses: Expr → Bool
  | Paren _ inner _ => inner.laysClauses
  | Annotation _ value _ annotation _ => value.laysClauses || annotation.laysClauses
  | FieldAccess (Some target) _ _ => target.isBracketedClauses
  | _ => False

--| A `match`, lambda, quantifier, block, `calc` or proof with a `then` (`rewrite`, `cases`, `byWalking`), whose lines go
--| in from where it starts, or an operator, call, annotation, field or brackets with one of those as an operand.
def Expr.laysClauses: Expr → Bool
  | Match _ _ _ _ | Binding _ _ _ _ _ | Block _ _ _ | Rewrite _ _ _ _ | Calc _ _ _ | Cases _ _ _ | Walk _ _ _ => True
  | Paren _ inner _ => inner.laysClauses
  | Annotation _ value _ annotation _ => value.laysClauses || annotation.laysClauses
  | Infix _ left _ right => left.laysClauses || right.laysClauses
  | Prefix _ operand => operand.laysClauses
  | App head arguments => head.laysClauses || anyLaysClauses arguments
  | FieldAccess (Some target) _ _ => target.laysClauses
  | _ => False

def anyLaysClauses: List Expr → Bool
  | [] => False
  | [expr, ..rest] => expr.laysClauses || anyLaysClauses rest

--| `appFrom`, but arguments that fill lines do so beside the function rather than with it, so its own lines aren't
--| indented as theirs are: the arms of `(match x with …) n`, the body of `(x => …) n` or of `(rewrite h then …) n`,
--| the steps of a `calc` and the lines of a block in brackets stay at 2 from the bracket's line. A function that can go
--| on one line is a fill of its own, which is measured whole: it stays on one line where it fits, and a body it doesn't
--| fit after goes below.
def appBeside (id keep: Nat) (between betweenFront: Bool) (headDoc: Doc) (front: List Doc)
    (lastDoc: Doc) (hug: Option Doc):
    Applied :=
  let laid := appFrom id keep between betweenFront headDoc front lastDoc hug
  let docs := [Nothing, ..front] ++ [lastDoc]
  let function := if headDoc.forcesBreak then headDoc else Fill [headDoc]
  if keep == docs.length then if between then laid else { doc = Doc.concat [function, Nest 4 (Fill docs)], hug = None }
  else if keep > 2 && !betweenFront then
    let beside := IdGroup id (Nest 4 (Fill (docs.take keep))) False
    let rest := Doc.concat (docs.drop keep |> .concatMap (doc => [HardLine, doc]))
    let broken := Doc.concat [function, beside, IfBroken id (Nest 4 rest) (Nest 2 rest)]
    let options := [Flatten (spaced ([headDoc, ..front] ++ [lastDoc]))] ++ optionList laid.hug ++ [broken]
    { laid | doc = Choice options }
  else laid

-- Operator chains.

--| A token's level among the operators that chain (`level`, S27): a broken
--| chain puts each operator of its level at the start of a line.
def Tok.chainLevel: Tok → Option Nat := match some
  | IffArrow => 0
  | Arrow => 1
  | OrOr => 2
  | AndAnd => 3
  | Equals | EqEq | NotEq | Lt | Le | Gt | Ge => 4
  | PlusPlus => 5
  | Plus | Minus => 6
  | Star | Slash | Percent => 7
  | PipeGt => 8

--| An operator's level, by its spelling.
def operatorLevel (operator: Word): Option Nat := Option.flatMap (operatorTok operator.text) Tok.chainLevel

--| A chain node's operator level, for `Binary` and `Arrow`.
def Expr.chainLevel: Expr → Option Nat
  | Infix InfixBinary _ operator _ | Infix InfixArrow _ operator _ => operatorLevel operator
  | _ => None

--| Whether a node is part of the chain at `level`: a `Binary` or `Arrow`
--| of that level (`chain_parts`).
def Expr.inChain (expr: Expr) (level: Option Nat): Bool :=
  expr |> matches | Infix InfixBinary _ _ _ | Infix InfixArrow _ _ _ => level.isSome && expr.chainLevel == level

--| An operator chain (`chain`, S27, S29): on one line if it fits,
--| otherwise each operator of its level starting a line at 2. The nested
--| chains of the same level are flattened into this one (`chain_parts`):
--| the first operand is the head, each operator and operand after it a
--| line of the tail.
--|
--| A chain whose first operand is a `match` is always broken, its arms on
--| lines of their own (SW-3680), and its operators stay at the chain's
--| column, where they can't read as part of the last arm.
def chain (level: Option Nat) (left: Expr) (operator: Word) (right: Expr) (around: Around): Doc :=
  chainOf (left.opensArms level) (chainLinks level True left operator right around)

--| A chain's docs, the first operand's and then the lines: grouped, the lines indented 2 unless the chain's
--| operators stay at its column (`arms`).
def chainOf (arms: Bool) (links: List Doc): Doc := match links with
  | [head, ..tail] => Doc.group (Doc.concat [head, Nest (if arms then 0 else 2) (Doc.concat tail)])
  | [] => Nothing

--| Whether the chain's first operand is a `match`.
def Expr.opensArms (expr: Expr) (level: Option Nat): Bool := match expr with
  | Match _ _ _ _ => True
  | Infix InfixBinary left _ _ | Infix InfixArrow left _ _ => expr.inChain level && left.opensArms level
  | _ => False

--| The flattened chain's docs: the first operand's, then for each operator
--| a `Line`, the operator, a space and its operand; a block operand starts
--| a line of its own below its operator. `first` says `left` starts the
--| chain.
def chainLinks (level: Option Nat) (first: Bool) (left: Expr) (operator: Word) (right: Expr) (around: Around):
    List Doc :=
  let operatorAround := around.next left.trails left.size
  let rightAround := around.next operator.trails (left.size + 1)
  linkDocs level first left around
    ++ [Line, operator.leaf operatorAround operatorAround.at, ..chainRight level right rightAround]

--| What follows a chain's operator: a block on a line of its own below it, else a space and the operand.
def chainRight (level: Option Nat) (right: Expr) (rightAround: Around): List Doc := match right with
  | Block _ _ _ => [Nest 2 (Doc.concat [HardLine, right.el rightAround])]
  | _ => [Doc.text " ", ..linkDocs level False right rightAround]

--| `chainLinks` before the `;` of the `let` whose value the chain ends: only its last operand prints otherwise.
def linksBeforeSemi (level: Option Nat) (first: Bool) (left: Expr) (operator: Word) (right: Expr) (around: Around):
    List Doc :=
  let operatorAround := around.next left.trails left.size
  let rightAround := around.next operator.trails (left.size + 1)
  linkDocs level first left around
    ++ [Line, operator.leaf operatorAround operatorAround.at, ..rightBeforeSemi level right rightAround]

--| `chainRight` before a `;`.
def rightBeforeSemi (level: Option Nat) (right: Expr) (rightAround: Around): List Doc := match right with
  | Infix InfixBinary left operator last | Infix InfixArrow left operator last if right.inChain level =>
    [Doc.text " ", ..linksBeforeSemi level False left operator last rightAround]
  | _ => [right.endAfter True rightAround]

--| An operand of the chain: its docs if it is a chain of the same level,
--| else the element. A `match` that starts the chain is inside an arm for
--| its own arms' sake (`arm_depth`).
def linkDocs (level: Option Nat) (first: Bool) (expr: Expr) (around: Around): List Doc := match expr with
  | Infix InfixBinary left operator right | Infix InfixArrow left operator right =>
    if expr.inChain level then chainLinks level first left operator right around else [expr.el around]
  | Match _ _ _ _ => [expr.el (if first then { around | site = around.site.inArm } else around)]
  | _ => [expr.el around]

-- Declarations.

--| A declaration's keyword, as written.
def DefKind.keywordText: DefKind → Text
  | DefPlain => "def"
  | DefTheorem => "theorem"
  | DefInstance => "instance"

--| `def name: T := e`, `theorem name ∀ (x: A) [b: B]: P := e` (`decl`,
--| `header`, S6 to S12): the header in an `IdGroup`, then the body after
--| `:=` as `bodyAfter` chooses, or below at 2 when the header broke. The
--| declaration's first token's own-line comments are the file's to print.
def defDoc (header: Header) (colonEq: Comments) (value: Expr): Doc :=
  let keyword := fixedWord header.kind.keywordText header.keyword
  let colon := fixedWord ":" header.colon
  let assign := fixedWord ":=" colonEq
  let result := header.result
  let start: Around := { before = False, hoisted = True, item = False, at = 0, site = Site.header }
  let headWords := [keyword, header.name] ++ optionWords header.forallKeyword
  let headSize := headWords.length
  let paramWords := groupsWords header.params
  let colonAt := headSize + paramWords.length
  let colonAround := start.next (trailsBack (paramWords.reverse ++ headWords.reverse)) colonAt
  let typeDoc := result.el (start.next colon.trails (colonAt + 1))
  let headDoc := spaced (headDocs start headWords)
  let headerDoc := match header.params with
    | [] =>
      let typed := if colon.trails then [Nest 4 (Doc.concat [HardLine, typeDoc])] else [Doc.text " ", Nest 4 typeDoc]
      Doc.concat ([headDoc, colon.leaf colonAround colonAt] ++ typed)
    | params =>
      paramsHeader headDoc (start.next (trailsBack headWords.reverse) headSize) params colon colonAround typeDoc
  let lastItem := match header.params.reverse with
    | [group, .._] => groupWords group
    | [] => headWords
  let inside :=
    (headWords.reverse.drop 1 |> .any Word.trails)
      || header.params.any groupHoldsComment
      || colon.trails
      || (result.words.reverse.drop 1 |> .any Word.trails)
      || (value.layoutBody && (lastCode lastItem).trails)
  let body := bodyAfter value assign ((start.next assign.trails (colonAt + 2 + result.size)).body value)
  defFrom headerDoc
    (headerDoc.forcesBreak || inside)
    (assign.leaf (start.next result.trails (colonAt + 1 + result.size)) (colonAt + 1 + result.size))
    body.fst
    body.snd

--| A definition's document from its parts: the header, whether it must break, the `:=`, and the body's two forms.
def defFrom (headerDoc: Doc) (breaks: Bool) (assignDoc below choice: Doc): Doc :=
  Doc.concat [IdGroup 0 headerDoc breaks, Doc.text " ", assignDoc, IfBroken 0 below choice]

--| A declaration with a value, as `defDoc` prints it, except a `calc`
--| after a comment that ends the header's last line, with none inside the
--| header (SW-5334). The comment puts the `:=` on a line of its own at 2;
--| displaced together with it, the steps go 2 in from that line, where at
--| 2 from the declaration they would line up with the `:=` and end the
--| body. An own-line comment before `:=` starts the `:=` line too, at 2
--| (SW-5368): the comment is printed outside the displaced part, so that
--| part starts at the column the comment leaves, and the steps go 2 in
--| from it. Slice 1 has no `calc`, so its proofs keep to `defDoc`.
def assignedDoc (header: Header) (colonEq: Comments) (value: Expr): Doc := match value with
  | Calc _ _ _ =>
    if !colonEq.above.isEmpty then
      let notes :=
        (fixedWord ":=" colonEq).leading { before = False, hoisted = False, item = False, at = 0, site = Site.header } 0
      notedBody notes (defDoc header { colonEq | above = [] } value)
    else
      let doc := defDoc header colonEq value
      if header.result.trails && !header.holdsComment then displacedBody doc else doc
  | _ => defDoc header colonEq value

--| `defFrom`'s document with `notes` (the `:=`'s own-line comments) before
--| the `:=`, and the `:=` and the body displaced together.
def notedBody (notes: List Doc): Doc → Doc
  | Concat [header, space, assign, IfBroken id below choice] =>
    Doc.concat [header, space, Doc.concat notes, Displaced (Doc.concat [assign, IfBroken id below choice])]
  | doc => doc

--| Whether a comment ends a line inside the header before a body laid out
--| from the header's last line, which then breaks: `defDoc`'s `inside`
--| for a `match`, `if`, block or `calc` (`comment_inside`).
def Header.holdsComment (header: Header): Bool :=
  let headWords := [fixedWord header.kind.keywordText header.keyword, header.name] ++ optionWords header.forallKeyword
  let lastItem := match header.params.reverse with
    | [group, .._] => groupWords group
    | [] => headWords
  (headWords.reverse.drop 1 |> .any Word.trails)
    || header.params.any groupHoldsComment
    || (fixedWord ":" header.colon).trails
    || (header.result.words.reverse.drop 1 |> .any Word.trails)
    || (lastCode lastItem).trails

--| `defFrom`'s document with the `:=` and the body displaced together;
--| any other document as it is.
def displacedBody: Doc → Doc
  | Concat [header, space, assign, IfBroken id below choice] =>
    Doc.concat [header, space, Displaced (Doc.concat [assign, IfBroken id below choice])]
  | doc => doc

--| A body whose layout is measured from the header's last line: a comment
--| after the last parameter makes the header break, since the `:` can't
--| join the comment's line.
def Expr.layoutBody: Expr → Bool := matches | Match _ _ _ _ | If _ _ _ _ _ _ _ | Block _ _ _ | Calc _ _ _

--| The last token that is no closer (`last_code`).
def lastCode (words: List Word): Word := words.reverse.dropWhile (word => isCloserText word.text) |> .headOr Word.none

--| The head's words, the keyword first: each stands after the one before.
def headDocs (around: Around): List Word → List Doc
  | [] => []
  | [word, ..rest] => [word.leaf around around.at, ..headDocs (around.next word.trails 1) rest]

--| Whether a comment ends a line inside a parameter group, rather than
--| after its last code token, where the header's lines may break anyway
--| (`comment_inside`'s `item_ends`).
def groupHoldsComment (group: Syntax.Group): Bool :=
  let back := (groupWords group).reverse
  let closers := back.takeWhile (word => isCloserText word.text)
  (closers.any Word.trails) || (back.drop (closers.length + 1) |> .any Word.trails)

--| A header with parameters (`header`, S6 to S8, D3564): on one line if it
--| fits; else the parameters fill lines at 4, each premise on a line of
--| its own, the type after the `:` on a line of its own at 4.
def paramsHeader (headDoc: Doc) (around: Around) (params: List Syntax.Group) (colon: Word)
    (colonAround: Around) (typeDoc: Doc):
    Doc :=
  let colonDoc := colon.leaf colonAround colonAround.at
  let colonBelow := colon.noted
  let docs := groupDocs around params
  let joined := if colonBelow then docs else attachLast docs colonDoc
  let runs := headerRuns [] [headDoc] (first := True) (previous := False) (joined.zip (premisesOf [] params))
  let colonApart := colonBelow || colonAround.before
  let gap :=
    if !colonApart then Line
    else if colon.trails then HardLine
    else Doc.text " "
  Nest 4 (Doc.concat (Doc.joinedWith Line runs ++ (if colonBelow then [Line, colonDoc] else []) ++ [gap, typeDoc]))

def groupDocs (around: Around): List Syntax.Group → List Doc
  | [] => []
  | [group, ..rest] =>
    let words := groupWords group
    [groupDoc group around, ..groupDocs (around.next (trailsBack words.reverse) words.length) rest]

--| The docs with `last` written against the last of them.
def attachLast (docs: List Doc) (last: Doc): List Doc := match docs.reverse with
  | [] => [last]
  | [final, ..earlier] => [Doc.concat [final, last], ..earlier].reverse

--| The header's lines: runs of variables, each a balanced fill, the first
--| starting with the head; each premise alone; a single variable between
--| premises on the line of the premise before it (D3571). `done` and
--| `run` are newest first.
def headerRuns (done run: List Doc) (first previous: Bool): List (Doc, Bool) → List Doc
  | [] => (if run.isEmpty then done else [balancedFill run.reverse first, ..done]).reverse
  | [(doc, True), ..rest] =>
    let flushed := if run.isEmpty then done else [balancedFill run.reverse first, ..done]
    headerRuns [doc, ..flushed] [] (first && run.isEmpty) True rest
  | [(doc, False), ..rest] =>
    let nextPremise := match rest with
      | [] => True
      | [(_, premise), .._] => premise
    match done with
      | [premise, ..earlier] if run.isEmpty && previous && nextPremise =>
        headerRuns [Fill [premise, doc], ..earlier] [] first False rest
      | _ => headerRuns done [doc, ..run] first False rest

--| A run of a header's variables as a fill, except that the last line never
--| holds one variable alone when the line above could give it a companion
--| (`balanced_fill`, SW-3193): that line's last variable moves down to it.
--| `first` says the run starts with the head, on the declaration's line;
--| the other lines start at the header's indentation, 4.
def balancedFill (items: List Doc) (first: Bool): Doc :=
  let Some [firstWidth, ..widths] := items.map Doc.flatWidth |> allSome else Fill items
  let starts := [0, ..fillStarts 1 (if first then firstWidth else 4 + firstWidth) widths]
  let lone := items.length - 1
  let [last, above, .._] := starts.reverse else Fill items
  let movedWidth := [firstWidth, ..widths].drop (lone - 1) |> .headOr 0
  let loneWidth := widths.reverse.headOr 0
  if last != lone || above + 1 >= last || 4 + movedWidth + 1 + loneWidth > width then Fill items
  else Doc.concat [Fill (items.take (lone - 1)), Line, Fill (items.drop (lone - 1))]

--| Where a greedy fill at 120 columns starts each line after the first:
--| item `k` on, at `column`.
def fillStarts (k column: Nat): List Nat → List Nat
  | [] => []
  | [next, ..rest] =>
    if column + 1 + next > width then [k, ..fillStarts (k + 1) (4 + next) rest]
    else fillStarts (k + 1) (column + 1 + next) rest

def allSome: List (Option Nat) → Option (List Nat)
  | [] => Some []
  | [None, .._] => None
  | [Some value, ..rest] => (allSome rest).map (values => [value, ..values])

-- Premises (D3564).

--| Which parameters are premises: the type has a relation or connective at
--| its top, or at the end of its `→`/`∀` chain, or applies a capitalised
--| name to an earlier parameter that is not a type (`premises`).
def premisesOf (earlier: List Text): List Syntax.Group → List Bool
  | [] => []
  | [group, ..rest] =>
    match group.annotation with
      | Some annotation =>
        let names := group.names.filter (.text != "_") |> .map .text
        [propositionIn earlier annotation, ..premisesOf (if annotation.isSort then earlier else earlier ++ names) rest]
      | None => [False, ..premisesOf earlier rest]

def Expr.isBlock: Expr → Bool := matches | Block _ _ _

def Expr.isSort: Expr → Bool := matches | Atom TypeU _ | Atom PropU _ | Universe _ _

--| Whether a type reads as a proposition (`is_proposition`).
def propositionIn (earlier: List Text): Expr → Bool
  | Infix InfixBinary _ operator _ => (operatorTok operator.text).any Tok.relation
  | Infix InfixArrow _ _ right => propositionIn earlier right
  | Infix InfixMembership _ _ _ | Infix InfixIff _ _ _ | Chain _ _ | Binding BindsExists _ _ _ _ => True
  | Binding BindsForall _ _ _ body => propositionIn earlier body
  | Prefix operator _ => operatorTok operator.text == Some Bang
  | Paren _ inner _ => propositionIn earlier inner
  | App (Atom _ head) arguments => capitalised head.text && arguments.any (.words.any (.text ∈ earlier))
  | _ => False

--| The operators whose application is a proposition.
def Tok.relation: Tok → Bool := matches | Equals | NotEq | Lt | Le | Gt | Ge | AndAnd | OrOr | EqEq

--| Whether a name's last part starts with a capital: `Even`, `List.Sorted`.
def capitalised (name: Text): Bool := name.splitOn "." |> .last |> .toList |> .headOr ' ' |> .isAsciiUppercase

--| What follows a `:=` or an arm's `=>` (`body_after`, S12, S17): the doc
--| for a header that broke (the value below at 2), and the choice for one
--| that didn't: on the line if all of it fits; a tuple, list or hugging
--| call below if it fits on one line there (D3571); a `match` whose `match
--| … with` fits on the line (D3553), a tuple or list on the line, a call
--| hugging its last argument, or a lambda with its body below (D3568); else
--| below. A block always goes below. Before a `;` it is `bodyBeforeSemi`.
def bodyAfter (value: Expr) (assign: Word) (around: Around): (Doc, Doc) :=
  let inside := { around | hoisted = True }
  let matched := value.matchedParts inside
  let doc := bodyDoc value matched around
  let below := Nest 2 (Doc.concat [HardLine, doc])
  if assign.trails || value.noted || value.isBlock then (below, below)
  else
    let hug := value.callHug inside
    let opens := value.opensBracket
    let lambda := value.lambdaHug inside doc
    let matchHug := matched.map .hug
    let oneLineBelow := if opens || hug.isSome then [OneLineBelow doc] else []
    let onLine :=
      if opens then [Doc.concat [Doc.text " ", doc]]
      else optionList (((matchHug.orElse lambda).orElse hug).map (open => Doc.concat [Doc.text " ", open]))
    (below, Choice ([Flatten (Doc.concat [Doc.text " ", doc])] ++ oneLineBelow ++ onLine ++ [below]))

--| The body of an arm or a `calc` step, whose `:=` or `=>` is `assign`: `bodyAfter`'s, or before the `;` of an
--| expression `let`, `bodyBeforeSemi`'s.
def endBody (value: Expr) (assign: Word) (around: Around) (semi: Bool): Doc :=
  if semi then bodyBeforeSemi value assign around else (bodyAfter value assign around).snd

--| `bodyAfter` before a `;`: the value stays on the line unless a comment puts it below or it is a block, since
--| below it would be a block that takes the `;` (`body_after`'s `stays`).
def bodyBeforeSemi (value: Expr) (assign: Word) (around: Around): Doc :=
  let inside := { around | hoisted = True }
  let doc := value.endEl True around
  if assign.trails || value.noted || value.isBlock then Nest 2 (Doc.concat [HardLine, doc])
  else
    let opened := match value with
      | Match keyword scrutinees withKeyword arms =>
        Some (matchParts keyword scrutinees withKeyword arms True inside).hug
      | Calc keyword first steps => Some (calcHug keyword first steps True inside)
      | Binding BindsLambda _ params arrow body => Some (lambdaBoth params arrow body True inside).snd
      | _ => value.callHug inside
    let onLine := Doc.concat [Doc.text " ", doc]
    Choice ([Flatten onLine] ++ optionList (opened.map (open => Doc.concat [Doc.text " ", open])) ++ [onLine])

--| The parts of a `match` value, for its first line to stay on the `:=`'s.
def Expr.matchedParts (value: Expr) (inside: Around): Option Matched :=
  value
    |> match some
      | Match keyword scrutinees withKeyword arms => matchParts keyword scrutinees withKeyword arms False inside

--| The value's document, from its `match` parts if it is one.
def bodyDoc (value: Expr) (matched: Option Matched) (around: Around): Doc := match matched with
  | Some parts => value.framed around parts.doc
  | None => value.el around

--| A call's hug, which may go on the `:=`'s line.
def Expr.callHug (value: Expr) (inside: Around): Option Doc := match value with
  | App head arguments => (appDocs head arguments inside).hug
  | _ => None

--| A value that opens its brackets on the `:=`'s line: a tuple, list or record.
def Expr.opensBracket: Expr → Bool := matches | Tuple _ _ _ _ | ListOf _ _ _ _ | Record _ _ _ _ _

--| A lambda's opened form, with its body below; a `calc` joins the line only when `calc` and its whole first
--| expression fit there (flat), never one line below: one that would wrap there goes below with the calc rather
--| than split across the steps' column.
def Expr.lambdaHug (value: Expr) (inside: Around) (doc: Doc): Option Doc := match value with
  | Binding BindsLambda _ params arrow body =>
    let (_, opened) := lambdaBoth params arrow body False inside
    Some opened
  | Calc keyword first steps => Some (calcHug keyword first steps False inside)
  | _ => None

-- Layout: blocks, `let`, `if` and `match` (slice 3).

--| An element after a space on its line; a block starts a line of its own
--| below at 2 instead (`join`, S12, S17).
def Expr.after (expr: Expr) (around: Around): Doc := expr.endAfter False around

--| `after`, for an element at the end of another (`endEl`).
def Expr.endAfter (expr: Expr) (semi: Bool) (around: Around): Doc := match expr with
  | Block _ _ _ => Nest 2 (Doc.concat [HardLine, expr.endEl semi around])
  | _ => Doc.concat [Doc.text " ", expr.endEl semi around]

--| A block's lines, each at the block's column (`block`, S17); an author's
--| blank line above a line after the first is kept. Only the last line can have an enclosing `match`'s next arm after
--| it, so a `match` in the others may keep its one arm on its line, inside an arm too (S20).
def blockDoc (first: Statement) (rest: List Statement) (result: Expr) (semi: Bool) (outer: Around): Doc :=
  let around := outer.placed AtBlock
  Doc.concat [
    first.el { around | site = around.site.outsideArms },
    ..laterLines around.site result semi first.trails (around.at + first.size) rest
  ]

def laterLines (site: Site) (result: Expr) (semi before: Bool) (at: Nat): List Statement → List Doc
  | [] => [HardLine, result.endEl semi { before, hoisted = False, item = True, at, site }]
  | [statement, ..rest] => [
    HardLine,
    statement.el { before, hoisted = False, item = True, at, site = site.outsideArms },
    ..laterLines site result semi statement.trails (at + statement.size) rest
  ]

def Statement.trails (statement: Statement): Bool := trailsBack statement.words.reverse

def Statement.size (statement: Statement): Nat := statement.words.length

--| A block's line before its value: a `let` or an expression.
def Statement.el (statement: Statement) (around: Around): Doc := match statement with
  | LetStatement binding =>
    framedBy (fixedWord "let" binding.keyword) around (letDoc binding LetLine { around | hoisted = True })
  | ExprStatement value => value.endEl False around
  | _ => Nothing

--| `let p := value` or `let p: T := value` (`let_line`, S17): the value as
--| a body after `:=` (S12), below when the line up to `:=` broke. An
--| expression `let`'s value never goes below the line: starting a line it
--| would be a block, whose `;` would be a sequence's. It starts on the `:=`
--| line unless a comment puts it below, or it is a block of its own.
def letDoc (binding: Let) (role: LetRole) (around: Around): Doc := match binding with
  | { keyword, pattern, annotation, colonEq, value } =>
    let letWord := fixedWord "let" keyword
    let assign := fixedWord ":=" colonEq
    let patternSize := pattern.words.length
    let annotationSize := (annotationWords annotation).length
    let assignAt := 1 + patternSize + annotationSize
    let typed := match annotation with
      | Some (colonComments, typeExpr) =>
        let colon := fixedWord ":" colonComments
        let colonAround := around.next (trailsBack pattern.words.reverse) (1 + patternSize)
        [
          colon.leaf colonAround colonAround.at,
          Doc.text " ",
          typeExpr.endEl False (around.next colon.trails (2 + patternSize))
        ]
      | None => []
    let assignAround := around.next (trailsBack ((letWords binding).reverse.drop (1 + value.size))) assignAt
    let head :=
      Doc.concat
        ([letWord.leaf around around.at, Doc.text " ", pattern.el (around.next letWord.trails 1)]
          ++ typed
          ++ [Doc.text " ", assign.leaf assignAround assignAround.at])
    let valueAround := around.next assign.trails (assignAt + 1)
    match role with
      | OwnBlock => Doc.concat [head, Nest 2 (Doc.concat [HardLine, value.endEl True (valueAround.placed AtBlock)])]
      | BeforeSemi =>
        if value.noted then Doc.concat [head, HardLine, value.endEl True valueAround]
        else if value.startsBelow around.site then
          Doc.concat [head, HardLine, unblockedValueEl value (valueAround.into value)]
        else Doc.concat [head, value.endAfter True valueAround]
      | LetLine =>
        let (below, choice) := bodyAfter value assign (valueAround.into value)
        let id := around.at + 1
        Doc.concat [IdGroup id head head.forcesBreak, IfBroken id below choice]

--| What a `let` line is.
type LetRole =
  --| A block's line.
  | LetLine
  --| An expression `let`'s, before its `;`.
  | BeforeSemi
  --| The same, with its value a block of its own below the `:=` (`Expr.ownBlock`).
  | OwnBlock

--| `let x := e; body` (`sequence`, S18): on one line if it fits, otherwise
--| a line break after the `;`, the body lined up where the `let` starts.
--| After a value that ends in a block, or is one of its own, the `;` starts
--| a line, 2 in and left of the block: ending the block's last line it would
--| be a sequence's. `semi` says that the `;` of another `let` follows the
--| body, which then starts no line, unless it is a block already.
def letInDoc (binding: Let) (semicolon: Comments) (body: Expr) (semi: Bool) (around: Around): Doc :=
  let size := (letWords binding).length
  let semicolonWord := fixedWord ";" semicolon
  let ownBlock := binding.value.ownBlock (fixedWord ":=" binding.colonEq) around.site
  let below := binding.valueBelow && !ownBlock
  let apart := ownBlock || binding.value.endsInBlock
  -- The lines of a `let` that isn't lined up after its bracket go at the block's column.
  let headAround :=
    if (apart && !ownBlock) || (semi && !below) then around.placed Deeper
    else if below && (around.site.inHeader || around.site.place.inParen) then around.placed AtBlock
    else around
  let letPart :=
    framedBy
      (fixedWord "let" binding.keyword)
      around
      (letDoc binding (if ownBlock then OwnBlock else BeforeSemi) headAround)
  let semiAround := around.next (trailsBack (letWords binding).reverse) size
  let semiDoc := semicolonWord.leaf semiAround semiAround.at
  let afterSemi := around.next semicolonWord.trails (size + 1)
  let bodyAround := if semi then afterSemi.placed Deeper else afterSemi
  let start := if apart then [Nest 2 letPart, Nest 2 (Doc.concat [HardLine, semiDoc])] else [letPart, semiDoc]
  let rest :=
    if semi then [body.endAfter True bodyAround]
    else [if below then Doc.text " " else Line, body.endEl False bodyAround]
  let doc := Doc.concat (start ++ rest)
  Doc.group (if below then doc else Align doc)

def BlockPlace.inParen: BlockPlace → Bool := matches | InParen

def BlockPlace.atBlock: BlockPlace → Bool := matches | AtBlock

--| Whether the expression's last tokens are a block's (`ends_in_block`).
def Expr.endsInBlock: Expr → Bool
  | Block _ _ _ => True
  | Binding _ _ _ _ last |
      LetIn _ _ last |
      If _ _ _ _ _ _ last |
      Infix _ _ _ last |
      Prefix _ last |
      Rewrite _ _ _ (Some (_, last)) |
      Rewrite _ _ (Some (_, last)) None |
      Cases _ _ (Some (_, last)) |
      Walk _ _ (Some (_, last)) => last.endsInBlock
  | Rewrite _ (RuleList rules) None None => lastRuleEndsInBlock rules
  | Match _ _ _ arms => lastArmEndsInBlock arms
  | Calc _ _ steps => lastStepEndsInBlock steps
  | _ => False

def lastRuleEndsInBlock: List RewriteRule → Bool
  | [] => False
  | [{ rule, .. }] => rule.endsInBlock
  | [_, ..rest] => lastRuleEndsInBlock rest

def lastArmEndsInBlock: List Arm → Bool
  | [] => False
  | [{ body = Some (_, body), .. }] => body.endsInBlock
  | [_] => False
  | [_, ..rest] => lastArmEndsInBlock rest

def lastStepEndsInBlock: List CalcStep → Bool
  | [] => False
  | [{ proof = Some (_, proof), .. }] => proof.endsInBlock
  | [{ operand, proof = None, .. }] => operand.endsInBlock
  | [_, ..rest] => lastStepEndsInBlock rest

--| Whether a comment in an expression `let`'s value puts it on the line below its `:=`, at the indentation in
--| force, a continuation of the `:=` line (`let_value_comment_below`): an own-line comment before it, or any in a
--| value `breaksOverComment` tells. The body after the `;` then stays on the value's line: one starting a line at
--| the `let`'s column would end the value's block (SW-4922).
def Let.valueBelow (binding: Let): Bool := binding.value.noted || binding.value.breaksOverComment

--| Whether an expression `let`'s value is a lambda or an `if` with a comment in it
--| (`let_value_breaks_over_comment`). The comment breaks a line inside the value, which at a deeper column would
--| start a block that takes the `let`'s `;`. Other values break over comments on the `:=` line (SW-3574, SW-5204,
--| SW-5367).
def Expr.breaksOverComment (value: Expr): Bool :=
  value |> matches | Binding BindsLambda _ _ _ _ | If _ None _ _ _ _ _ => value.holdsComment

--| Whether such a value starts below the `:=` and keeps its own breaks there (`unblockedValueEl`). One that holds
--| a `let` of its own stays on the line, and so does one in a header, where no block holds the `let` (SW-5472).
def Expr.startsBelow (value: Expr) (site: Site): Bool := value.breaksOverComment && !value.holdsLet && !site.inHeader

--| Whether an expression `let` is anywhere in the element (`holds_let`): only one has a `;` in these slices.
def Expr.holdsLet (expr: Expr): Bool := expr.words.any (.text == ";")

--| Whether an expression `let`'s value, after `assign`, is a block of its own, below the `:=` and right of the `;`
--| (`let_value_own_block`, SW-8960): where a comment makes it, or what it ends in, a block that would take the `;`.
def Expr.ownBlock (value: Expr) (assign: Word) (site: Site): Bool :=
  let below := value.noted || value.startsBelow site
  let ends := value.endsInBlock || (site.place.isDeeper && value.takesSemi)
  let starts := (!value.isBlock || value.noted) && (assign.trails || (below && ends))
  starts || value.commentBeforeEnd ((value.noted || value.breaksOverComment) && !site.inHeader)

def BlockPlace.isDeeper: BlockPlace → Bool := matches | Deeper

--| An element that another ends in.
type Ending = {
  last: Expr,
  --| Whether a comment ends the line of the `=>`, `then`, `else`, `:=` or `;` before it; `None` after anything else.
  opener: Option Bool
}

--| What the element ends in, what that ends in, and so on.
def Expr.endings: Expr → List Ending
  | Binding _ _ _ arrow last => [{ last, opener = Some arrow.trails }, ..last.endings]
  | LetIn _ semicolon last => [{ last, opener = Some semicolon.after.isSome }, ..last.endings]
  | If _ _ _ _ _ elseKeyword last => [{ last, opener = Some elseKeyword.trails }, ..last.endings]
  | Rewrite _ _ _ (Some (thenComments, last)) |
      Cases _ _ (Some (thenComments, last)) |
      Walk _ _ (Some (thenComments, last)) => [{ last, opener = Some thenComments.after.isSome }, ..last.endings]
  | Rewrite _ _ (Some (_, last)) None | Block _ _ last | Infix _ _ _ last | Prefix _ last | Effect _ last =>
    [{ last, opener = None }, ..last.endings]
  | Rewrite _ (RuleList rules) None None => ruleEndings rules
  | Match _ _ _ arms => armEndings arms
  | Calc _ _ steps => stepEndings steps
  | _ => []

def ruleEndings: List RewriteRule → List Ending
  | [] => []
  | [{ rule, .. }] => [{ last = rule, opener = None }, ..rule.endings]
  | [_, ..rest] => ruleEndings rest

def armEndings: List Arm → List Ending
  | [] => []
  | [{ body = Some (arrow, last), .. }] => [{ last, opener = Some arrow.trails }, ..last.endings]
  | [_] => []
  | [_, ..rest] => armEndings rest

def stepEndings: List CalcStep → List Ending
  | [] => []
  | [{ proof = Some (colonEq, last), .. }] => [{ last, opener = Some colonEq.after.isSome }, ..last.endings]
  | [{ operand, proof = None, .. }] => [{ last = operand, opener = None }, ..operand.endings]
  | [_, ..rest] => stepEndings rest

--| Whether a comment puts what the element ends in on a line of its own after a `=>`, `then`, `else`, `:=` or `;`,
--| where it is a block to the parser and takes the `;` after it (`comment_before_end`). `safeLambda` leaves out a
--| lambda's own `=>`: its body starts at the value's column (`unblockedValueEl`). Before a value that ends in a
--| block of several lines, whose `;` has a line of its own, only a comment on the `let`'s line counts: what follows
--| it would start in the `;`'s column.
def Expr.commentBeforeEnd (value: Expr) (safeLambda: Bool): Bool :=
  commentEnds value.endsInBlock safeLambda value value.endings

def commentEnds (block safe: Bool) (expr: Expr): List Ending → Bool
  | [] => False
  | [{ last, opener }, ..rest] =>
    let commented := opener.isSome && !last.isBlock && (last.noted || opener == Some True)
    if block && !expr.onLetLine then False
    else if commented && !(safe && expr.isLambda) then
      if block then !(expr.isQuantifier && last.noted) else endsWhole last rest
    else commentEnds block False last rest

--| Whether the form's last element starts on the form's first line.
def Expr.onLetLine: Expr → Bool := matches | Binding _ _ _ _ _ | Rewrite _ _ _ _ | Cases _ _ _ | Walk _ _ _ | Prefix _ _

def Expr.isLambda: Expr → Bool := matches | Binding BindsLambda _ _ _ _

def Expr.isQuantifier: Expr → Bool := matches | Binding BindsForall _ _ _ _ | Binding BindsExists _ _ _ _

--| Whether a `;` after the element, where that is a block's line, goes on with it as a sequence (`takes_semi`). The
--| parser looks for one only after a whole expression, which a `calc` step without a proof and a `rewrite`'s last
--| rule aren't.
def Expr.takesSemi (expr: Expr): Bool := endsWhole expr expr.endings

def endsWhole (expr: Expr): List Ending → Bool
  | [] => !(expr |> matches | Rewrite _ _ _ _)
  | [{ last, opener }, ..rest] =>
    if last.isOpen then endsWhole last rest else opener.isSome || !(expr |> matches | Calc _ _ _ | Rewrite _ _ _ _)

--| Whether the element is a construct that takes in a whole expression at its end.
def Expr.isOpen: Expr → Bool := matches
  | Binding _ _ _ _ _ |
    LetIn _ _ _ |
    If _ _ _ _ _ _ _ |
    Match _ _ _ _ |
    Calc _ _ _ |
    Rewrite _ _ _ _ |
    Cases _ _ _ |
    Walk _ _ _ |
    Infix InfixArrow _ _ _

--| An expression `let`'s value that breaks over a comment (`safe_let_value`), before its `;`: a lambda's body
--| on the line after `=>`, and an `if`'s branches each on its keyword's line, so no line of the value starts
--| right of its first.
def unblockedValueEl (value: Expr) (around: Around): Doc := match value with
  | Binding BindsLambda _ params arrow body if !body.isBlock =>
    let inside := { around | hoisted = True }
    let words := paramsWords params
    let size := words.length
    let arrowDoc := arrow.leaf (inside.next (trailsBack words.reverse) size) (inside.at + size)
    let bodyDoc := body.endEl True (inside.next arrow.trails (size + 1))
    value.framed around (Doc.concat [spaced (paramDocs inside params ++ [arrowDoc]), HardLine, bodyDoc])
  | If keyword None condition thenKeyword whenTrue elseKeyword whenFalse =>
    let inside := { around | hoisted = True }
    let clauses :=
      ifClauses
        (unblocked := True)
        (semi := True)
        Nothing
        keyword
        condition
        thenKeyword
        whenTrue
        elseKeyword
        whenFalse
        inside
    value.framed around (clausesDoc clauses around.site)
  | _ => value.endEl True around

--| `if c then a else b` (`if_`, S19): on one
--| line if it fits, otherwise one clause a line at the `if`'s column, each
--| branch after its keyword if it fits, else below at 2. A chain with an
--| `else if` is a table of cases, never one line (D3605).
def ifDoc (keyword: Word) (condition: Expr) (thenKeyword: Word) (whenTrue: Expr) (elseKeyword: Word) (whenFalse: Expr)
    (semi: Bool) (around: Around):
    Doc :=
  let clauses :=
    ifClauses (unblocked := False) semi Nothing keyword condition thenKeyword whenTrue elseKeyword whenFalse around
  clausesDoc clauses around.site

--| An `if`'s clauses together. At its block's column none may be left of the
--| line it starts on, since the clause would end the block; deeper, one may.
def clausesDoc (clauses: List Doc) (site: Site): Doc :=
  let doc := Doc.group (Doc.concat ((if clauses.length > 2 then [BreakParent] else []) ++ Doc.joinedWith Line clauses))
  if site.place.atBlock then FromLine 0 doc else doc

--| The clauses of an `if` and of the `else if`s after it, each a group;
--| `prefix` is the `else ` before an `else if`'s `if`. An `if` that a
--| comment puts on the line after its `else` is a branch of its own.
--| `unblocked` keeps each branch on its keyword's line (`unblockedValueEl`),
--| and `semi`, a `;` after the `if`, the last one, unless it is a block.
def ifClauses (unblocked semi: Bool) (prefix: Doc) (keyword: Word) (condition: Expr) (thenKeyword: Word)
    (whenTrue: Expr) (elseKeyword: Word) (whenFalse: Expr) (around: Around):
    List Doc :=
  let thenAt := 1 + condition.size
  let elseAt := thenAt + 1 + whenTrue.size
  let thenAround := around.next condition.trails thenAt
  let elseAround := around.next whenTrue.trails elseAt
  let otherAround := around.next elseKeyword.trails (elseAt + 1)
  let head := Doc.concat [
    prefix,
    keyword.leaf around around.at,
    condition.after (around.next keyword.trails 1),
    Doc.text " ",
    thenKeyword.leaf thenAround thenAround.at
  ]
  let gap := if unblocked then Doc.text " " else Line
  let clause :=
    Doc.group
      (Doc.concat [
        head,
        Nest 2 (Doc.concat [gap, whenTrue.endEl False ((around.next thenKeyword.trails (thenAt + 1)).placed AtBlock)])
      ])
  let elseDoc := elseKeyword.leaf elseAround elseAround.at
  match whenFalse with
    | If nextKeyword None nextCondition nextThen nextTrue nextElse nextFalse if !whenFalse.noted
        && !elseKeyword.trails => [
      clause,
      ..ifClauses unblocked semi
        (Doc.concat [elseDoc, Doc.text " "])
        nextKeyword
        nextCondition
        nextThen
        nextTrue
        nextElse
        nextFalse
        otherAround
    ]
    | _ =>
      -- On the `else`'s line and nested, its lines are right of the block's column.
      let nested := unblocked && !whenFalse.noted && !elseKeyword.trails
      let branch := whenFalse.endEl semi (if nested then otherAround.placed Deeper else otherAround)
      let last :=
        if semi && !unblocked && !whenFalse.isBlock then [Doc.text " ", branch] else [Nest 2 (Doc.concat [gap, branch])]
      [clause, Doc.group (Doc.concat [elseDoc, ..last])]

--| A `match`'s document, and the form that hugs a `:=` line, its `match …
--| with` unbroken (D3553).
type Matched = { doc: Doc, hug: Doc }

--| `match e, f with` and its arms (`alternatives`, S20, D3566): two or more
--| arms one a line at 2; one may share the line, but not inside another
--| `match`'s arm, where the arms after it would read as its own.
def matchParts (keyword: Word) (scrutinees: List Scrutinee) (withKeyword: Word) (arms: List Arm)
    (semi: Bool) (around: Around):
    Matched :=
  let words := scrutineesWords scrutinees
  let withAt := 1 + words.length
  let withAround := around.next (trailsBack (words.reverse ++ [keyword])) withAt
  let head :=
    Doc.concat
      ([keyword.leaf around around.at]
        ++ scrutineeDocs around.site True keyword.trails (around.at + 1) scrutinees
        ++ [Doc.text " ", withKeyword.leaf withAround withAround.at])
  let many := arms.length >= 2 || around.site.arm
  let armsDoc :=
    Nest 2 (Doc.concat (armLines around.site.inHeader many semi withKeyword.trails (around.at + withAt + 1) arms))
  let doc := Doc.concat [head, armsDoc]
  let hug := Doc.concat [Flatten head, armsDoc]
  if many then { doc, hug } else { doc = Doc.group doc, hug = Doc.group hug }

--| The matched expressions, a comma and a space between each two. A comment
--| before the comma doesn't displace the next: a comma is no closer.
def scrutineeDocs (site: Site) (first before: Bool) (at: Nat): List Scrutinee → List Doc
  | [] => []
  | [{ value, .. }, ..rest] =>
    let around := { before, hoisted = False, item = False, at, site }
    (if first then [] else [Closing ","])
      ++ [value.after around, ..scrutineeDocs site (first := False) (before := False) (at + value.size) rest]

--| Each arm on a line at 2 (or, alone, perhaps on the `with` line), an
--| author's blank line above it kept. `header` says the `match` is in a
--| declaration's header.
def armLines (header many semi before: Bool) (at: Nat): List Arm → List Doc
  | [] => []
  | [arm, ..rest] =>
    let words := arm.words
    [
      if many then HardLine else Line,
      arm.el (semi && rest.isEmpty) {
        before,
        hoisted = False,
        item = True,
        at,
        site = { arm = True, inHeader = header, place = AtBlock }
      },
      ..armLines header many semi (trailsBack words.reverse) (at + words.length) rest
    ]

def Arm.el (arm: Arm) (semi: Bool) (around: Around): Doc :=
  framedBy arm.bar around (armDoc arm semi { around | hoisted = True })

--| `| p, q if c => body` (`arm`, S21): the patterns continuing at 4 from
--| the `|` if too long; the body as after `:=`, but a `match` always below.
--| An absurd arm, with no `=>`, is its tokens on a line (`join`). Before a
--| `;` (`semi`) a body that no comment puts below stays on the arm's line.
def armDoc (arm: Arm) (semi: Bool) (around: Around): Doc := match arm with
  | { bar, patterns, guard, body = Some (arrow, value) } =>
    let patternWords := patternsWords patterns
    let guardSize := (guardWords guard).length
    let arrowAt := 1 + patternWords.length + guardSize
    let guardAround := around.next (trailsBack ([bar, ..patternWords].reverse)) (1 + patternWords.length)
    let arrowAround := around.next (trailsBack ([bar, ..patternWords] ++ guardWords guard).reverse) arrowAt
    let head :=
      Nest 2
        (Doc.concat
          ([bar.leaf around around.at]
            ++ patternDocs around.site True bar.trails (around.at + 1) patterns
            ++ guardDocs guard guardAround
            ++ [Doc.text " ", arrow.leaf arrowAround arrowAround.at]))
    -- A body on the line of the last arm before a `;` is right of the block's column.
    let bodyAround := if semi then around.placed Deeper else around
    let valueAround := (bodyAround.next arrow.trails (arrowAt + 1)).into value
    match value with
      | Match _ _ _ _ | Calc _ _ _ =>
        if semi && !value.noted then Doc.concat [head, Doc.text " ", value.endEl True valueAround]
        else Doc.concat [head, Nest 2 (Doc.concat [HardLine, value.endEl semi valueAround])]
      | _ => Doc.concat [head, endBody value arrow valueAround semi]
  | { bar, patterns, guard, body = None } =>
    let patternWords := patternsWords patterns
    let guardAround := around.next (trailsBack ([bar, ..patternWords].reverse)) (1 + patternWords.length)
    Doc.concat
      ([bar.leaf around around.at]
        ++ patternDocs around.site True bar.trails (around.at + 1) patterns
        ++ guardDocs guard guardAround)

--| An arm's patterns, after the `|`, a comma and a space between each two,
--| as in `scrutineeDocs`.
def patternDocs (site: Site) (first before: Bool) (at: Nat): List Pattern → List Doc
  | [] => []
  | [pattern, ..rest] =>
    let words := pattern.words
    (if first then [] else [Closing ","])
      ++ [
        Doc.text " ",
        pattern.el { before, hoisted = False, item = False, at, site },
        ..patternDocs site (first := False) (before := False) (at + words.length) rest
      ]

--| ` if c` after an arm's patterns.
def guardDocs (guard: Option Guard) (around: Around): List Doc := match guard with
  | Some { keyword, condition, .. } =>
    let doc :=
      Doc.concat [keyword.leaf { around | hoisted = True } around.at, condition.after (around.next keyword.trails 1)]
    [Doc.text " ", framedBy keyword around doc]
  | None => []

--| A pattern: a name, `_`, a literal, or a constructor applied to those,
--| which prints as a call of plain arguments (`app`, D3569); from slice 4b,
--| `(p)` and `()` (`join`), tuples and lists (`comma_bracket`), and a
--| constructor applied to those (`app`).
def Pattern.el (pattern: Pattern) (around: Around): Doc :=
  let inside := { around | hoisted = True }
  match pattern with
    | PatternWord _ word => word.leaf around around.at
    | PatternCtor name arguments =>
      if arguments.all Pattern.simple then
        let docs := [name.leaf inside around.at, ..argumentPatterns around.site name.trails (around.at + 1) arguments]
        let commented := wordsCommented name (patternsWords arguments)
        framedBy name around (if commented then spaced docs else Nest 4 (Fill (patternItems docs arguments)))
      else framedBy name around (patternApp name arguments inside)
    | PatternParen open inner close =>
      framedBy open around
        (Doc.concat [
          open.opening inside close,
          inner.el (around.next open.trails 1),
          close.leaf (around.next (trailsBack inner.words.reverse) (1 + inner.words.length)) around.at
        ])
    | PatternAbsurd open close =>
      framedBy open around (Doc.concat [open.opening inside close, close.leaf (around.next open.trails 1) around.at])
    | PatternTuple open items _ close =>
      framedBy open around (Doc.group (patternBracket (tuple := True) open items [] None close inside))
    | PatternList open items _ tail close =>
      let at := around.at + 1 + (patternsWords items).length
      let tailDoc := match tail with
        | Some (dots, rest) =>
          let start := itemAround around.site (items.isEmpty && open.trails) at
          Some (Doc.concat [dots.leaf start at, rest.el (start.next dots.trails 1)])
        | None => None
      framedBy open around
        (Doc.group (patternBracket (tuple := False) open items (tailWords tail) tailDoc close inside))
    | PatternRecord fields => framedBy fields.open around (Doc.group (fieldsContent fields inside))
    | PatternCtorFields name fields =>
      framedBy name around
        (Doc.concat [name.leaf inside around.at, Doc.text " ", fieldsJoined fields (around.next name.trails 1)])
    | _ => Nothing

def argumentPatterns (site: Site) (before: Bool) (at: Nat): List Pattern → List Doc
  | [] => []
  | [pattern, ..rest] =>
    let words := pattern.words
    [
      pattern.el { before, hoisted = False, item = False, at, site },
      ..argumentPatterns site (trailsBack words.reverse) (at + words.length) rest
    ]

--| Whether a comment sits between the words, after `previous` (whose
--| arguments are single words, `comment_between`).
def wordsCommented (previous: Word): List Word → Bool
  | [] => False
  | [next, ..rest] => previous.trails || next.noted || wordsCommented next rest

--| A pattern call's fill items: a `_` can't start a line, so it joins the
--| item before it (`fill_items`). `docs` has the constructor's first.
def patternItems (docs: List Doc) (arguments: List Pattern): List Doc := match docs with
  | [] => []
  | [head, ..rest] => mergeUnderscores head (rest.zip arguments)

def mergeUnderscores (current: Doc): List (Doc, Pattern) → List Doc
  | [] => [current]
  | [(doc, PatternWord Underscore _), ..rest] => mergeUnderscores (Doc.concat [current, Doc.text " ", doc]) rest
  | [(doc, _), ..rest] => [current, ..mergeUnderscores doc rest]

-- Slice 4b's patterns.

--| Whether a pattern may stay on its constructor's line when the others
--| go below (`simple`): a token. Rust's `[]` pattern is no `List` node, so
--| it is not simple, unlike the expression.
def Pattern.simple: Pattern → Bool := matches | PatternWord _ _

--| A constructor with an argument that is no token (`app`, with no hug: no
--| pattern can hug): on one line if it fits, else the constructor and its
--| leading tokens on the line (filling lines at 4 when there are two or
--| more) and each other argument on its own line, as `appDocs`.
def patternApp (name: Word) (arguments: List Pattern) (around: Around): Doc :=
  let docs := [name.leaf around around.at, ..argumentPatterns around.site name.trails (around.at + 1) arguments]
  let keep := 1 + keptPatterns name arguments
  let kept := docs.take keep
  let fillFront := keep > 2 && !wordsCommented name (patternsWords (arguments.take (keep - 1)))
  let id := around.at + 1
  let frontDoc := if fillFront then IdGroup id (Nest 4 (Fill (patternItems kept arguments))) False else spaced kept
  let rest := Doc.concat (docs.drop keep |> .concatMap (doc => [HardLine, doc]))
  let restDoc := if fillFront then IfBroken id (Nest 4 rest) (Nest 2 rest) else Nest 2 rest
  Choice [Flatten (spaced docs), Doc.concat [frontDoc, restDoc]]

--| How many of a constructor's arguments stay on its line (`keep`): the
--| tokens right after it, up to one after a comment.
def keptPatterns (previous: Word): List Pattern → Nat
  | [] => 0
  | [argument, ..rest] =>
    if argument.simple && !previous.trails then 1 + keptPatterns (argument.words.headOr Word.none) rest else 0

--| A tuple or list pattern's parts, not yet grouped (`comma_bracket_content`):
--| a tuple of only names and `_` fills its lines (D3572, proof-tuples.md
--| §5); otherwise each item is on a line of its own at 2 when broken, a
--| list's `..rest` the last (`tail`, its words in `rest`), the `..` and
--| the pattern with nothing between. `[]` is its two brackets (`join`).
def patternBracket (tuple: Bool) (open: Word) (items: List Pattern) (rest: List Word) (tail: Option Doc)
    (close: Word) (around: Around):
    Doc :=
  let words := [open, ..patternsWords items] ++ rest ++ [close]
  let closer := close.leaf (around.next (trailsBack (words.reverse.drop 1)) (words.length - 1)) around.at
  let prefix := open.opening around close
  let bare := tuple && items.all Pattern.plainName
  let holds := (words.filter Word.trails |> .length) > (if trailsBack words.reverse then 1 else 0)
  if items.isEmpty && tail.isNone then Doc.concat [prefix, closer]
  else if tuple && !holds && items.all Pattern.plainName then
    Doc.concat [prefix, Nest 2 (Fill (patternCells bare around.site open.trails (around.at + 1) items)), closer]
  else
    let body := brokenPatterns bare around.site True open.trails (around.at + 1) items tail
    let parts := [prefix, Nest 2 (Doc.concat body), SoftLine, closer]
    Doc.concat (if holds then parts ++ [BreakParent] else parts)

--| A name or `_` with no comment above it: what a filled tuple pattern holds.
def Pattern.plainName: Pattern → Bool := matches | PatternWord Lower word | PatternWord Underscore word => !word.noted

--| A filled tuple pattern's cells: each item with its comma.
def patternCells (bare: Bool) (site: Site) (before: Bool) (at: Nat): List Pattern → List Doc
  | [] => []
  | [item] => [item.el (firstAround bare site before at)]
  | [item, ..rest] => [
    Doc.concat [item.el (firstAround bare site before at), Closing ","],
    ..patternCells (bare := False) site (before := False) (at + item.words.length) rest
  ]

--| A broken tuple or list pattern's items, as `brokenItems`, then a list's
--| `..rest`.
def brokenPatterns (bare: Bool) (site: Site) (first before: Bool) (at: Nat) (items: List Pattern) (tail: Option Doc):
    List Doc :=
  match items with
    | [] =>
      match tail with
        | Some doc => [if first then SoftLine else Line, doc]
        | None => []
    | [item, ..rest] =>
      let more := !rest.isEmpty || tail.isSome
      [if first then SoftLine else Line, item.el (firstAround bare site before at)]
        ++ (if more then [Closing ","] else [])
        ++ brokenPatterns (bare := False) site (first := False) (before := False) (at + item.words.length) rest tail

--| `(name := value)`, a named argument (`join`: no rule of its own).
def namedArgDoc (open name colonEq: Word) (value: Expr) (close: Word) (around: Around): Doc := Doc.concat [
  open.opening around close,
  name.leaf (around.next open.trails 1) (around.at + 1),
  Doc.text " ",
  colonEq.leaf (around.next name.trails 2) (around.at + 2),
  Doc.text " ",
  value.el (around.next colonEq.trails 3),
  close.leaf (around.next value.trails (3 + value.size)) around.at
]

--| `(value: T)`, a type annotation (`join`: no rule of its own), the `:`
--| touching the value as in a parameter (R3).
def annotationDoc (open: Word) (value: Expr) (colon: Word) (annotation: Expr) (close: Word) (around: Around): Doc :=
  let colonAt := 1 + value.size
  Doc.concat [
    open.opening around close,
    value.el (around.next open.trails 1),
    colon.leaf (around.next value.trails colonAt) (around.at + colonAt),
    Doc.text " ",
    annotation.el (around.next colon.trails (colonAt + 1)),
    close.leaf (around.next annotation.trails (colonAt + 1 + annotation.size)) around.at
  ]

-- Slice 4c's records and membership.

--| `x ∈ s` (`join`: Rust has no rule of its own for `Membership`): never
--| breaks between its operands.
def membershipDoc (left: Expr) (operator: Word) (right: Expr) (semi: Bool) (around: Around): Doc :=
  let operatorAround := around.next left.trails left.size
  Doc.concat [
    left.el around,
    Doc.text " ",
    operator.leaf operatorAround operatorAround.at,
    right.endAfter semi (around.next operator.trails (left.size + 1))
  ]

--| `name = value` in a record (`join`).
def recordFieldDoc (name equals: Word) (value: Expr) (around: Around): Doc := Doc.concat [
  name.leaf around around.at,
  Doc.text " ",
  equals.leaf (around.next name.trails 1) (around.at + 1),
  value.after (around.next equals.trails 2)
]

--| A record's parts, not yet grouped (`comma_bracket_content` with brace
--| edges): `{ a = 1, b }` flat, else each field on a line of its own at 2
--| and `}` alone. An update's record and its `|` stay on the `{` line.
--| Unlike a list, a record never fills its lines.
def recordContent (open: Word) (base: Option (Expr, Word)) (fields: List Expr) (close: Word) (around: Around): Doc :=
  let whole := Record open base fields False close
  let closer := close.leaf (around.next whole.trailsBeforeClose (whole.size - 1)) around.at
  let opener := open.opening around close
  let (prefix, before, at) := match base with
    | Some (record, bar) =>
      let barAround := around.next record.trails (1 + record.size)
      (
        Doc.concat [
          opener,
          Doc.text " ",
          record.el (around.next open.trails 1),
          Doc.text " ",
          bar.leaf barAround barAround.at
        ],
        bar.trails,
        around.at + 2 + record.size
      )
    | None => (opener, open.trails, around.at + 1)
  let parts := [prefix, Nest 2 (Doc.concat (recordItems around.site before at fields)), Line, closer]
  Doc.concat (if whole.holdsTrailingComment then parts ++ [BreakParent] else parts)

--| A broken record's fields: each starts a line, with its comma after it.
def recordItems (site: Site) (before: Bool) (at: Nat): List Expr → List Doc
  | [] => []
  | [item] => [Line, item.el (itemAround site before at)]
  | [item, ..rest] =>
    [Line, item.el (itemAround site before at), Closing ",", ..recordItems site False (at + item.size) rest]

--| A record as a call's last argument: as it is, and opened.
def huggedRecord (open: Word) (base: Option (Expr, Word)) (fields: List Expr) (close: Word) (around: Around):
    (Doc, Option Doc) :=
  let content := recordContent open base fields close { around | hoisted = True }
  (framedBy open around (Group content content.forcesBreak), Some (framedBy open around (Group content True)))

--| `x` or `x = p` in a record pattern (`join`: Rust's tree has no node
--| for it).
def FieldPattern.el (field: FieldPattern) (around: Around): Doc := match field with
  | { name, value = Some (equals, pattern) } => Doc.concat [
    name.leaf around around.at,
    Doc.text " ",
    equals.leaf (around.next name.trails 1) (around.at + 1),
    Doc.text " ",
    pattern.el (around.next equals.trails 2)
  ]
  | { name, value = None } => name.leaf around around.at

--| A record pattern's parts, not yet grouped (`comma_bracket_content`
--| with brace edges): flat, else each field and the `..` on a line of
--| their own at 2 and `}` alone.
def fieldsContent (fields: FieldsPattern) (around: Around): Doc := match fields with
  | { open, fields = items, rest, close, .. } =>
    let words := fields.words
    let closer := close.leaf (around.next (trailsBack (words.reverse.drop 1)) (words.length - 1)) around.at
    let holds := (words.filter Word.trails |> .length) > (if trailsBack words.reverse then 1 else 0)
    let body := fieldItems around.site open.trails (around.at + 1) items rest
    let parts := [open.opening around close, Nest 2 (Doc.concat body), Line, closer]
    Doc.concat (if holds then parts ++ [BreakParent] else parts)

--| A broken record pattern's fields, then its `..`.
def fieldItems (site: Site) (before: Bool) (at: Nat) (items: List FieldPattern) (rest: Option Word): List Doc :=
  match items with
    | [] =>
      match rest with
        | Some dots => [Line, dots.leaf (itemAround site before at) at]
        | None => []
    | [field, ..others] =>
      let more := !others.isEmpty || rest.isSome
      [Line, field.el (itemAround site before at)]
        ++ (if more then [Closing ","] else [])
        ++ fieldItems site False (at + field.words.length) others rest

--| `C { x, y = p, .. }`'s braces and fields (`join`: in Rust's tree they
--| are the constructor's children, not a bracket node), on one line. The
--| slice has them without comments.
def fieldsJoined (fields: FieldsPattern) (around: Around): Doc := match fields with
  | { open, fields = items, rest, close, .. } =>
    let words := fields.words
    let restAt := around.at + 1 + (fieldPatternsWords items).length
    let restDocs := match rest with
      | Some dots => [dots.leaf (around.next False (restAt - around.at)) restAt]
      | None => []
    Doc.concat [
      open.leaf around around.at,
      Doc.text " ",
      Doc.joined (joinedFields around.site (around.at + 1) items ++ restDocs) (Doc.concat [Closing ",", Doc.text " "]),
      Doc.text " ",
      close.leaf (around.next False (words.length - 1)) around.at
    ]

def joinedFields (site: Site) (at: Nat): List FieldPattern → List Doc
  | [] => []
  | [field, ..rest] => [
    field.el { before = False, hoisted = False, item = False, at, site },
    ..joinedFields site (at + field.words.length) rest
  ]

-- Slice 5a's declarations.

--| Where a declaration's first token stands: its own-line comments are
--| the file's to print (`file_comments`).
def declStart (site: Site): Around := { before = False, hoisted = True, item = False, at = 0, site }

--| `namespace Name` (`join`: the node has no rule of its own).
def namespaceDoc (keyword: Comments) (name: Word): Doc :=
  let keywordWord := fixedWord "namespace" keyword
  let start := declStart Site.header
  Doc.concat [keywordWord.leaf start 0, Doc.text " ", name.leaf (start.next keywordWord.trails 1) 1]

--| `test "name" := e` (`decl` with a head and a body only): the head in an
--| `IdGroup`, which a comment after `test` breaks, then the body after
--| `:=` as `bodyAfter` chooses.
def testDoc (keyword: Comments) (name: Word) (colonEq: Comments) (value: Expr): Doc :=
  let keywordWord := fixedWord "test" keyword
  let assign := fixedWord ":=" colonEq
  let start := declStart Site.header
  let headDoc := spaced (headDocs start [keywordWord, name])
  let (below, choice) := bodyAfter value assign ((start.next assign.trails 3).body value)
  Doc.concat [
    IdGroup 0 headDoc (headDoc.forcesBreak || keywordWord.trails),
    Doc.text " ",
    assign.leaf (start.next name.trails 2) 2,
    IfBroken 0 below choice
  ]

--| `import M (a, b as c)` or `import M (..)` (`import`, `comma_bracket`):
--| flat if it fits, else one item a line at 2, the `)` on its own line.
--| Each item is a node in Rust's tree, so a comment before it displaces
--| it.
def importDoc (keyword: Comments) (path: Word) (open: Comments) (imported: Imported) (close: Comments): Doc :=
  let keywordWord := fixedWord "import" keyword
  let openWord := fixedWord "(" open
  let closeWord := fixedWord ")" close
  let start := declStart Site.header
  let inner := importedWords imported
  let all := [keywordWord, path, openWord, ..inner] ++ [closeWord]
  let holds := (all.filter Word.trails |> .length) > (if trailsBack all.reverse then 1 else 0)
  let prefix := Doc.concat [
    keywordWord.leaf start 0,
    Doc.text " ",
    path.leaf (start.next keywordWord.trails 1) 1,
    Doc.text " ",
    openWord.opening (start.next path.trails 2) closeWord
  ]
  let items := match imported with
    | ImportAll dots => [SoftLine, (fixedWord ".." dots).leaf (itemAround Site.header openWord.trails 3) 3]
    | ImportItems list => importItemDocs (first := True) openWord.trails (at := 3) list
  let closer := closeWord.leaf (start.next (trailsBack [openWord, ..inner].reverse) (3 + inner.length)) 2
  let parts := [prefix, Nest 2 (Doc.concat items), SoftLine, closer]
  Doc.group (Doc.concat (if holds then parts ++ [BreakParent] else parts))

--| The tokens between an import's brackets, commas left out.
def importedWords: Imported → List Word
  | ImportAll dots => [fixedWord ".." dots]
  | ImportItems items => items.flatMap .words

def ImportItem.words (item: ImportItem): List Word := match item.alias with
  | Some (asComments, alias) => [item.name, fixedWord "as" asComments, alias]
  | None => [item.name]

--| A broken import's items, as `brokenItems`: each starts a line, with its
--| comma after it.
def importItemDocs (first before: Bool) (at: Nat): List ImportItem → List Doc
  | [] => []
  | [item] => [if first then SoftLine else Line, item.el (itemAround Site.header before at)]
  | [item, ..rest] =>
    let words := item.words
    [
      if first then SoftLine else Line,
      item.el (itemAround Site.header before at),
      Closing ",",
      ..importItemDocs False (trailsBack words.reverse) (at + words.length) rest
    ]

--| `name` or `name as alias`, framed as a node.
def ImportItem.el (item: ImportItem) (around: Around): Doc :=
  let inside := { around | hoisted = True }
  let named := item.name.leaf inside around.at
  let doc := match item.alias with
    | Some (asComments, alias) =>
      let asWord := fixedWord "as" asComments
      Doc.concat [
        named,
        Doc.text " ",
        asWord.leaf (around.next item.name.trails 1) (around.at + 1),
        Doc.text " ",
        alias.leaf (around.next asWord.trails 2) (around.at + 2)
      ]
    | None => named
  framedBy item.name around doc

--| `def f: A → B` and its arms (`decl` with `Arms`): the header as
--| `defDoc`'s, inside the arms' depth (`arm_depth`), then each arm on a
--| line of its own at 2.
def defArmsDoc (header: Header) (arms: List Arm): Doc :=
  let keyword := fixedWord header.kind.keywordText header.keyword
  let colon := fixedWord ":" header.colon
  let result := header.result
  let start := declStart Site.header.inArm
  let headWords := [keyword, header.name] ++ optionWords header.forallKeyword
  let headSize := headWords.length
  let paramWords := groupsWords header.params
  let colonAt := headSize + paramWords.length
  let colonAround := start.next (trailsBack (paramWords.reverse ++ headWords.reverse)) colonAt
  let typeDoc := result.el (start.next colon.trails (colonAt + 1))
  let headDoc := spaced (headDocs start headWords)
  let headerDoc := match header.params with
    | [] =>
      let typed := if colon.trails then [Nest 4 (Doc.concat [HardLine, typeDoc])] else [Doc.text " ", Nest 4 typeDoc]
      Doc.concat ([headDoc, colon.leaf colonAround colonAt] ++ typed)
    | params =>
      paramsHeader headDoc (start.next (trailsBack headWords.reverse) headSize) params colon colonAround typeDoc
  let inside :=
    (headWords.reverse.drop 1 |> .any Word.trails)
      || header.params.any groupHoldsComment
      || colon.trails
      || (result.words.reverse.drop 1 |> .any Word.trails)
  let headerWords := headWords ++ paramWords ++ [colon] ++ result.words
  Doc.concat [
    IdGroup 0 headerDoc (headerDoc.forcesBreak || inside),
    Nest 2
      (Doc.concat
        (armLines
          (header := False)
          (many := True)
          (semi := False)
          (trailsBack headerWords.reverse)
          (colonAt + 1 + result.size)
          arms))
  ]

-- Proof steps: `rewrite` (slice 6a).

--| A fixed token and the expression after it, if they are there.
def afterWords (text: Text): Option (Comments, Expr) → List Word
  | Some (comments, value) => [fixedWord text comments, ..value.words]
  | None => []

--| A rule's tokens: `<` and `-` when it is reversed, then the rule's.
def RewriteRule.words (rule: RewriteRule): List Word := match rule with
  | { reverse = Some (less, minus), rule = value } => [fixedWord "<" less, fixedWord "-" minus, ..value.words]
  | { reverse = None, rule = value } => value.words

def rulesWords: List RewriteRule → List Word
  | [] => []
  | [rule, ..rest] => rule.words ++ rulesWords rest

--| The rules' tokens: the list's, or `repeatedly` and the set's.
def Rules.words: Rules → List Word
  | RuleList rules => rulesWords rules
  | Repeatedly word set => [fixedWord "repeatedly" word, ..set.words]

def RuleSet.words (set: RuleSet): List Word := match set with
  | { open, rules, close, .. } => [fixedWord "[" open, ..rulesWords rules] ++ [fixedWord "]" close]

--| `rewrite rules then body` (`rewrite`, S36, D3668): on one line if it
--| fits; otherwise the body below at 2, and if the rules don't fit on the
--| `rewrite` line, one rule a line at 4 with `then` at the end of the
--| last. Without `then`, several rules lay out as they do before one, and
--| a single rule (with its `at`) is joined by spaces. The `at` and its
--| target stay with the last rule; `repeatedly` and its set are one item.
--| Before a `;` (`semi`) the body stays after `then`, unless it is a block.
def rewriteDoc (keyword: Comments) (rules: Rules) (target body: Option (Comments, Expr)) (semi: Bool) (around: Around):
    Doc :=
  let word := fixedWord "rewrite" keyword
  let keywordDoc := word.leaf around around.at
  let rulesAround := around.next word.trails 1
  let rulesEnd := semi && body.isNone
  let ruled := match rules with
    | RuleList list => ruleDocs target rulesEnd rulesAround list
    | Repeatedly repeatedly set =>
      let repeatedlyWord := fixedWord "repeatedly" repeatedly
      let setWords := set.words
      [
        repeatedlyWord.leaf rulesAround rulesAround.at,
        Doc.text " ",
        ruleSetDoc set (rulesAround.next repeatedlyWord.trails 1),
        ..targetDocs target rulesEnd (rulesAround.next (trailsBack setWords.reverse) (1 + setWords.length))
      ]
  let several := match rules with
    | RuleList [_, _, .._] => True
    | _ => False
  let ruledWords := [word, ..rules.words] ++ afterWords "at" target
  match body with
    | None =>
      if several then Doc.group (Doc.concat [keywordDoc, Doc.text " ", Nest 4 (Doc.concat ruled)])
      else Doc.concat [keywordDoc, Doc.text " ", ..ruled]
    | Some (thenComments, value) =>
      let thenWord := fixedWord "then" thenComments
      let offset := ruledWords.length
      let thenAround := around.next (trailsBack ruledWords.reverse) offset
      let head :=
        Doc.group
          (Doc.concat [
            keywordDoc,
            Doc.text " ",
            Nest 4 (Doc.concat ruled),
            Doc.text " ",
            thenWord.leaf thenAround thenAround.at
          ])
      let bodyDoc := value.endEl semi (around.next thenWord.trails (offset + 1))
      if semi && !value.isBlock then Doc.group (Doc.concat [head, Doc.text " ", bodyDoc])
      else Doc.group (Doc.concat [head, Nest 2 (Doc.concat [Line, bodyDoc])])

--| `at` and its target after the last rule, if there; `around` is where
--| the `at` stands.
def targetDocs (target: Option (Comments, Expr)) (semi: Bool) (around: Around): List Doc := match target with
  | Some (atComments, value) =>
    let atWord := fixedWord "at" atComments
    [Doc.text " ", atWord.leaf around around.at, Doc.text " ", value.endEl semi (around.next atWord.trails 1)]
  | None => []

--| The rules, each with its comma and a `Line` after it, the last followed
--| by `at` and its target.
def ruleDocs (target: Option (Comments, Expr)) (semi: Bool) (around: Around): List RewriteRule → List Doc
  | [] => []
  | [last] =>
    let words := last.words
    [
      last.el (semi && target.isNone) around,
      ..targetDocs target semi (around.next (trailsBack words.reverse) words.length)
    ]
  | [rule, ..rest] =>
    let words := rule.words
    [
      rule.el False around,
      Closing ",",
      Line,
      ..ruleDocs target semi (around.next (trailsBack words.reverse) words.length) rest
    ]

--| `[r1, <- r2]` after `repeatedly` (`comma_bracket` for `RewriteRules`):
--| flat if it fits, else each rule on a line at 2 and `]` alone; never
--| filled. A node in Rust's tree, framed by its `[`.
def ruleSetDoc (set: RuleSet) (around: Around): Doc := match set with
  | { open, rules, close, .. } =>
    let openWord := fixedWord "[" open
    let closeWord := fixedWord "]" close
    let words := set.words
    let holds := (words.filter Word.trails |> .length) > (if trailsBack words.reverse then 1 else 0)
    let closer := closeWord.leaf (around.next (trailsBack (words.reverse.drop 1)) (words.length - 1)) around.at
    let parts := [
      openWord.opening { around | hoisted = True } closeWord,
      Nest 2 (Doc.concat (brokenRules around.site True openWord.trails (around.at + 1) rules)),
      SoftLine,
      closer
    ]
    framedBy openWord around (Doc.group (Doc.concat (if holds then parts ++ [BreakParent] else parts)))

--| A broken set's rules, as `brokenItems`: each starts a line, with its
--| comma after it.
def brokenRules (site: Site) (first before: Bool) (at: Nat): List RewriteRule → List Doc
  | [] => []
  | [rule] => [if first then SoftLine else Line, rule.el False (itemAround site before at)]
  | [rule, ..rest] =>
    let words := rule.words
    [
      if first then SoftLine else Line,
      rule.el False (itemAround site before at),
      Closing ",",
      ..brokenRules site False (trailsBack words.reverse) (at + words.length) rest
    ]

--| A rule as the node it is in Rust's tree (`RewriteRule`, printed by
--| `join`): `<-` glued, a space, the rule.
def RewriteRule.el (rule: RewriteRule) (semi: Bool) (outer: Around): Doc :=
  let around := outer.placed Deeper
  let inside := { around | hoisted = True }
  match rule with
    | { reverse = Some (less, minus), rule = value } =>
      let lessWord := fixedWord "<" less
      let minusWord := fixedWord "-" minus
      framedBy lessWord around
        (Doc.concat [
          lessWord.leaf inside around.at,
          minusWord.leaf (around.next lessWord.trails 1) (around.at + 1),
          Doc.text " ",
          value.endEl semi (around.next minusWord.trails 2)
        ])
    | { reverse = None, rule = value } => framedBy value.firstWord around (value.endEl semi inside)

--| `calc e0` and its steps, one a line at 2 (`calc`, S35); a blank line
--| above a step is kept. The first expression doesn't hug (`no_hug`): what
--| it opened downwards would share the steps' column, so the slice keeps
--| out a first expression that could (`hugsNowhere`). The steps go right of
--| the line the `calc` starts on, whatever holds it: left of that, a step
--| would end the block the line is in.
def calcDoc (keyword: Comments) (first: Expr) (steps: List CalcStep) (semi: Bool) (around: Around): Doc :=
  FromLine 1 (Doc.concat [calcHead keyword first around, calcStepsDoc first steps semi around])

--| A `calc` that joins the line before it, with `calc e0` whole there.
def calcHug (keyword: Comments) (first: Expr) (steps: List CalcStep) (semi: Bool) (around: Around): Doc :=
  FromLine 1 (Doc.concat [Flatten (calcHead keyword first around), calcStepsDoc first steps semi around])

--| `calc e0`, the line the steps follow.
def calcHead (keyword: Comments) (first: Expr) (around: Around): Doc :=
  let calcWord := fixedWord "calc" keyword
  Doc.concat [calcWord.leaf around around.at, Doc.text " ", first.endEl False (around.next calcWord.trails 1)]

def calcStepsDoc (first: Expr) (steps: List CalcStep) (semi: Bool) (around: Around): Doc :=
  Nest 2 (Doc.concat (stepLines semi first.trails (around.at + 1 + first.size) around.site steps))

def stepLines (semi before: Bool) (at: Nat) (site: Site): List CalcStep → List Doc
  | [] => []
  | [step, ..rest] =>
    let words := step.words
    [
      HardLine,
      step.el (semi && rest.isEmpty) { before, hoisted = False, item = True, at, site },
      ..stepLines semi (trailsBack words.reverse) (at + words.length) site rest
    ]

def CalcStep.words (step: CalcStep): List Word := match step with
  | { underscore, relation, operand, proof } =>
    [fixedWord "_" underscore, relation, ..operand.words] ++ afterWords ":=" proof

def stepsWords: List CalcStep → List Word
  | [] => []
  | [step, ..rest] => step.words ++ stepsWords rest

--| `_ R e := proof` (`calc_step`, S35): on one line if it fits, otherwise
--| the proof below at 2 as after a declaration's `:=`; `_ R e` itself
--| breaks at 2. A step is a node in Rust's tree, framed by its `_`.
def CalcStep.el (step: CalcStep) (semi: Bool) (outer: Around): Doc := match step with
  | { underscore, relation, operand, proof } =>
    let around := outer.placed Deeper
    let underscoreWord := fixedWord "_" underscore
    let inside := { around | hoisted = True }
    let relationDoc := Doc.concat [
      underscoreWord.leaf inside around.at,
      Doc.text " ",
      relation.leaf (around.next underscoreWord.trails 1) (around.at + 1),
      Doc.text " ",
      operand.endEl (semi && proof.isNone) (around.next relation.trails 2)
    ]
    let doc := match proof with
      | None => relationDoc
      | Some (colonEq, value) =>
        let assign := fixedWord ":=" colonEq
        let assignAt := 2 + operand.size
        Doc.concat [
          Nest 2 relationDoc,
          Doc.text " ",
          assign.leaf (around.next operand.trails assignAt) (around.at + assignAt),
          endBody value assign ((around.next assign.trails (assignAt + 1)).into value) semi
        ]
    framedBy underscoreWord around doc
