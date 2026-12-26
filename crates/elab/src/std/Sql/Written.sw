import Sql.Kind (IntegerKind)
import Sql.Wrong (Extra)
import Sql.Written.Token (Word, Param, Sign, Finish)
import Sql.Written.Expr (Plain, Count, Extreme, Rank)
import Sql.Written.Operand (OfRef, OfParam)
import Sql.Written.Atom (Compare, Nullity)

--| `Sql.Written`: a query written as SQL text, for what the pipes of
--| [`Sql.Query`] can't say. The text is read when the program is checked
--| and compared with a [`Sql.Schema`]: a table or column the schema
--| lacks, a parameter given a value of the wrong type, a result column of
--| the wrong name or type, or one that may be null read as a type that
--| can't be, is a fault, and a [`Sql.Checked`] can't be made of a
--| statement with one. Values never go in the text: they are `$1`, `$2`,
--| and travel apart.
--|
--| What is read, and nothing else:
--|
--| - `select` of columns (`owner`, `p.owner`), `count(*)`, `min(c)`,
--|   `max(c)`, and the window functions `row_number()`, `rank()`,
--|   `dense_rank()`, `count(*)`, `min(c)`, `max(c)` with `over
--|   (partition by … order by …)`; each may be named with `as`;
--| - `distinct`, and `distinct on (…)`;
--| - `from` a table, with `join` and `left join … on`;
--| - `where` and `on`: comparisons of a column with a column or a
--|   parameter, `is null`, `is not null`, joined by `and`, `or`, `not`
--|   and brackets;
--| - `group by`; `union` and `union all`; `order by` with `asc`, `desc`,
--|   `nulls first`, `nulls last`; `limit $n`;
--| - `for update` and `for update skip locked`;
--| - `with name as (…)`, each query seeing the ones before it.
--|
--| Anything else is a fault that says where: a literal, a subquery,
--| `having`, another function, a write. A statement is never passed on
--| unread.
--|
--| It is run with `checked.fetch values` ([`Sql.Checked.fetch`]). A
--| written statement has no meaning on the model unless its author gives
--| one: nothing here says what rows a text gives, so the model fails
--| saying so, and never answers empty. [`Sql.Checked.meaning`] puts a
--| plain function beside the text for the model to answer with; that the
--| two agree is then the author's word, which theorems about the program
--| lean on.

--| A piece of a statement's text and where it starts, counted in
--| characters from 0. A `Word` is a name or keyword, in lower case as
--| SQL reads an unquoted name; `Finish` is the end of the text.
type Sql.Written.Token =
  | Word (at: Nat) (text: Text)
  | Param (at: Nat) (number: Nat)
  | Sign (at: Nat) (text: Text)
  | Finish (at: Nat)

--| A token as a message shows it.
def Sql.Written.Token.shown: (token: Sql.Written.Token) → Text
  | Word _ text => "`${text}`"
  | Param _ number => "`$${number}`"
  | Sign _ text => "`${text}`"
  | Finish _ => "the end"

--| What is wrong with a statement, and where in its text.
type Sql.Written.Fault = { at: Nat, problem: Text }

--| The tokens read so far, latest first, and the word or parameter being
--| read, its characters latest first.
type Sql.Written.Scan = {
  done: List Sql.Written.Token,
  start: Nat,
  word: List Char,
  param: Bool
}

--| The tokens with the word being read, if any, finished.
def Sql.Written.Scan.flush (scan: Sql.Written.Scan): List Sql.Written.Token :=
  if scan.param then [Param scan.start ((Text.fromList scan.word.reverse).toNat.getOr 0), ..scan.done]
  else if scan.word.isEmpty then scan.done
  else [Word scan.start (Text.fromList scan.word.reverse).toAsciiLower, ..scan.done]

--| Read one more character.
def Sql.Written.Scan.step (scan: Sql.Written.Scan) (next: (Nat, Char)): Sql.Written.Scan :=
  let char := next.snd
  if char.isAsciiAlphanumeric || char == '_' then
    if scan.word.isEmpty && !scan.param then { scan | start = next.fst, word = [char] }
    else { scan | word = [char, ..scan.word] }
  else if char == '$' then { done = scan.flush, start = next.fst, word = [], param = True }
  else if char.isWhitespace then { done = scan.flush, start = next.fst, word = [], param = False }
  else { done = [Sign next.fst (Text.fromList [char]), ..scan.flush], start = next.fst, word = [], param = False }

--| `<=`, `>=`, `<>` and `!=` as one mark each.
def Sql.Written.joinMarks: (tokens: List Sql.Written.Token) → List Sql.Written.Token
  | [] => []
  | [Sign at first, Sign next second, ..rest] =>
    if next == at + 1
      && (first ++ second == "<=" || first ++ second == ">=" || first ++ second == "<>" || first ++ second == "!=") then
      [Sign at (first ++ second), ..Sql.Written.joinMarks rest]
    else [Sign at first, ..Sql.Written.joinMarks [Sign next second, ..rest]]
  | [token, ..rest] => [token, ..Sql.Written.joinMarks rest]

--| A text's tokens, ending with `Finish`.
def Sql.Written.tokens (text: Text): List Sql.Written.Token :=
  let scan := text.toList.withIndex.foldLeft { done = [], start = 0, word = [], param = False } Sql.Written.Scan.step
  Sql.Written.joinMarks [Finish text.length, ..scan.flush].reverse

--| The marks that are read. Any other (a quote, a semicolon, an
--| arithmetic sign) is a fault.
def Sql.Written.marks: List Text := ["(", ")", ",", ".", "*", "=", "<", ">", "<=", ">=", "<>", "!="]

--| A word that PostgreSQL would take for another of the statement's
--| ([`Sql.cutAlike`]), as a fault. A long name given by `with` could
--| otherwise be read where a table of the schema is meant.
def Sql.Written.cut (tokens: List Sql.Written.Token): Option Sql.Written.Fault :=
  let words := tokens.filterMap (match some | Word _ text => text)
  let (long, other) <- Sql.cutAlike words
  tokens.findMap (match
    | Word at text =>
      if text == long then
        Some {
          at,
          problem = "PostgreSQL cuts a name at 63 bytes, so ${long} and ${other} are one: write a shorter name"
        }
      else None
    | _ => None)

--| The first character that isn't read, as a fault.
def Sql.Written.strange (tokens: List Sql.Written.Token): Option Sql.Written.Fault :=
  tokens.findMap (match
    | Sign at text =>
      if text ∈ Sql.Written.marks then None
      else
        Some {
          at,
          problem = if text == "'" || text == "\"" then
            "a quoted text or name isn't read: a value is given as a parameter, `$1`"
          else "the character ${text} isn't read"
        }
    | _ => None)

--| Words that can't be a table's, column's or alias's name here.
def Sql.Written.reserved: List Text := ["select", "distinct", "on", "from", "join", "inner", "left", "right", "full",
  "outer", "cross", "natural", "where", "group", "by", "having", "order", "asc", "desc", "nulls", "first", "last",
  "limit", "offset", "for", "update", "skip", "locked", "union", "all", "intersect", "except", "with", "as", "and",
  "or", "not", "is", "null", "over", "partition", "window", "in", "exists", "case", "when", "then", "else", "end",
  "true", "false", "insert", "delete", "into", "values", "set", "returning", "like", "between", "using", "fetch",
  "share", "nowait", "recursive"]

--| The fault of finding something other than what a statement needs.
def Sql.Written.expected (what: Text): (tokens: List Sql.Written.Token) → Result a Sql.Written.Fault
  | [token, .._] => Err { at = token.at, problem = "expected ${what}, and found ${token.shown}" }
  | [] => Err { at = 0, problem = "expected ${what}" }

--| A column as written: `name`, or `table.name`.
type Sql.Written.Ref = { at: Nat, qualifier: Option Text, name: Text }

--| A reference as a message shows it.
def Sql.Written.Ref.shown (ref: Sql.Written.Ref): Text := match ref.qualifier with
  | Some qualifier => "${qualifier}.${ref.name}"
  | None => ref.name

--| One column of an `order by`. The direction is read and not kept: it
--| changes no name or type.
type Sql.Written.Window = {
  partition: List Sql.Written.Ref,
  order: List Sql.Written.Ref
}

--| What a `select` gives for one column: a column; `count(*)`; `min` or
--| `max` of a column; `row_number()`, `rank()` or `dense_rank()`. The
--| middle two may be over a window, and the last always is.
type Sql.Written.Expr =
  | Plain (ref: Sql.Written.Ref)
  | Count (at: Nat) (over: Option Sql.Written.Window)
  | Extreme (at: Nat) (function: Text) (ref: Sql.Written.Ref) (over: Option Sql.Written.Window)
  | Rank (at: Nat) (function: Text) (over: Sql.Written.Window)

--| Where an expression starts.
def Sql.Written.Expr.at: (expr: Sql.Written.Expr) → Nat
  | Plain ref => ref.at
  | Count at _ => at
  | Extreme at _ _ _ => at
  | Rank at _ _ => at

--| One column of a `select`, with the name `as` gives it.
type Sql.Written.Item = { expr: Sql.Written.Expr, alias: Option Text }

--| The right side of a comparison.
type Sql.Written.Operand =
  | OfRef (ref: Sql.Written.Ref)
  | OfParam (at: Nat) (number: Nat)

--| One test of a condition. How the tests are joined (`and`, `or`,
--| `not`, brackets) is read and not kept: it changes no name or type.
type Sql.Written.Atom =
  | Compare (left: Sql.Written.Ref) (right: Sql.Written.Operand)
  | Nullity (ref: Sql.Written.Ref)

--| A table in `from` or `join`, with the name the statement calls it by.
type Sql.Written.Source = { at: Nat, table: Text, alias: Text }

--| A `join`: `outer` for a `left join`, whose columns may all be null.
type Sql.Written.Join = {
  outer: Bool,
  source: Sql.Written.Source,
  on: List Sql.Written.Atom
}

--| One `select … from … where … group by …`. `distinct` is `Some []` for
--| a plain `distinct` and the columns of a `distinct on`.
type Sql.Written.Core = {
  at: Nat,
  distinct: Option (List Sql.Written.Ref),
  items: List Sql.Written.Item,
  from: Sql.Written.Source,
  joins: List Sql.Written.Join,
  tests: List Sql.Written.Atom,
  group: List Sql.Written.Ref
}

--| A query: one `select`, or several joined by `union`, then the `order
--| by`, `limit` and locking clause that apply to the whole. `limit` is
--| where the parameter is and its number; `lock` is where `for update`
--| is.
type Sql.Written.Body = {
  first: Sql.Written.Core,
  rest: List Sql.Written.Core,
  order: List Sql.Written.Ref,
  limit: Option (Nat, Nat),
  lock: Option Nat
}

--| A whole statement: the `with` queries by name, then the query.
type Sql.Written.Statement = {
  named: List (Sql.Written.Source, Sql.Written.Body),
  body: Sql.Written.Body
}

--| Read a column.
def Sql.Written.ref: (tokens: List Sql.Written.Token)
      → Result (Sql.Written.Ref, List Sql.Written.Token) Sql.Written.Fault
  | [Word at qualifier, Sign _ ".", Word _ name, ..rest] => Ok ({ at, qualifier = Some qualifier, name }, rest)
  | [Word at name, Sign _ "(", .._] => Err { at, problem = "the function ${name} isn't read" }
  | [Word at name, ..rest] =>
    if name ∈ Sql.Written.reserved then Sql.Written.expected "a column" [Word at name]
    else if (name.toList.take 1).all .isAsciiDigit then
      Err { at, problem = "a number in the text isn't read: a value is given as a parameter, `$1`" }
    else Ok ({ at, qualifier = None, name }, rest)
  | tokens => Sql.Written.expected "a column" tokens

--| Read columns separated by commas, each with the `asc`, `desc` and
--| `nulls first` or `nulls last` of an `order by` when `ordered`.
def Sql.Written.refs (ordered: Bool):
    (fuel: Nat)
      → (tokens: List Sql.Written.Token)
      → Result (List Sql.Written.Ref, List Sql.Written.Token) Sql.Written.Fault
  | Zero, tokens => Sql.Written.expected "a column" tokens
  | Succ fuel, tokens =>
    let (first, afterRef) <- Sql.Written.ref tokens
    let afterWay := match afterRef with
      | [Word _ way, ..more] => if ordered && (way == "asc" || way == "desc") then more else afterRef
      | _ => afterRef
    let rest := match afterWay with
      | [Word _ "nulls", Word _ place, ..more] =>
        if ordered && (place == "first" || place == "last") then more else afterWay
      | _ => afterWay
    match rest with
      | [Sign _ ",", ..more] =>
        let (others, after) <- Sql.Written.refs ordered fuel more
        Ok ([first, ..others], after)
      | _ => Ok ([first], rest)

--| Read what follows `over`: `(partition by … order by …)`.
def Sql.Written.window (fuel: Nat):
    (tokens: List Sql.Written.Token) → Result (Sql.Written.Window, List Sql.Written.Token) Sql.Written.Fault
  | [Sign _ "(", ..inside] =>
    let (partition, afterPartition) <- match inside with
      | [Word _ "partition", Word _ "by", ..more] => Sql.Written.refs False fuel more
      | _ => Ok ([], inside)
    let (order, afterOrder) <- match afterPartition with
      | [Word _ "order", Word _ "by", ..more] => Sql.Written.refs True fuel more
      | _ => Ok ([], afterPartition)
    match afterOrder with
      | [Sign _ ")", ..rest] => Ok ({ partition, order }, rest)
      | _ => Sql.Written.expected "`)` to end the window" afterOrder
  | tokens => Sql.Written.expected "`(` after `over`" tokens

--| Read an `over (…)`, if one is next.
def Sql.Written.over (fuel: Nat):
    (tokens: List Sql.Written.Token) → Result (Option Sql.Written.Window, List Sql.Written.Token) Sql.Written.Fault
  | [Word _ "over", ..rest] =>
    let (window, after) <- Sql.Written.window fuel rest
    Ok (Some window, after)
  | tokens => Ok (None, tokens)

--| Read what one column of a `select` is.
def Sql.Written.expr (fuel: Nat) (tokens: List Sql.Written.Token):
    Result (Sql.Written.Expr, List Sql.Written.Token) Sql.Written.Fault :=
  match tokens with
    | [Word at "count", Sign _ "(", Sign _ "*", Sign _ ")", ..rest] =>
      let (window, after) <- Sql.Written.over fuel rest
      Ok (Count at window, after)
    | [Word at "sum", Sign _ "(", .._] =>
      Err {
        at,
        problem = "`sum` isn't read: the sum of a bigint column is a numeric, which the library has no type for"
      }
    | [Word at function, Sign _ "(", Sign _ ")", Word _ "over", ..rest] =>
      if function == "row_number" || function == "rank" || function == "dense_rank" then
        let (window, after) <- Sql.Written.window fuel rest
        Ok (Rank at function window, after)
      else Err { at, problem = "the function ${function} isn't read" }
    | [Word at function, Sign _ "(", ..rest] =>
      if function == "min" || function == "max" then
        let (ref, afterRef) <- Sql.Written.ref rest
        match afterRef with
          | [Sign _ ")", ..afterClose] =>
            let (window, after) <- Sql.Written.over fuel afterClose
            Ok (Extreme at function ref window, after)
          | _ => Sql.Written.expected "`)`" afterRef
      else Err { at, problem = "the function ${function} isn't read" }
    | _ =>
      let (ref, after) <- Sql.Written.ref tokens
      Ok (Plain ref, after)

--| Read one column of a `select`, with its `as` name.
def Sql.Written.item (fuel: Nat) (tokens: List Sql.Written.Token):
    Result (Sql.Written.Item, List Sql.Written.Token) Sql.Written.Fault :=
  let (expr, afterExpr) <- Sql.Written.expr fuel tokens
  match afterExpr with
    | [Word _ "as", Word at alias, ..rest] =>
      if alias ∈ Sql.Written.reserved then Sql.Written.expected "a name after `as`" [Word at alias]
      else Ok ({ expr, alias = Some alias }, rest)
    | _ => Ok ({ expr, alias = None }, afterExpr)

--| Read the columns of a `select`, separated by commas.
def Sql.Written.items: (fuel: Nat)
      → (tokens: List Sql.Written.Token)
      → Result (List Sql.Written.Item, List Sql.Written.Token) Sql.Written.Fault
  | Zero, tokens => Sql.Written.expected "a column" tokens
  | Succ fuel, tokens =>
    let (first, rest) <- Sql.Written.item fuel tokens
    match rest with
      | [Sign _ ",", ..more] =>
        let (others, after) <- Sql.Written.items fuel more
        Ok ([first, ..others], after)
      | _ => Ok ([first], rest)

--| Read a condition: tests joined by `and` and `or`, with `not` and
--| brackets. `wanted` says a test must come next; `depth` counts the
--| brackets open.
def Sql.Written.tests (wanted: Bool) (depth: Nat) (found: List Sql.Written.Atom):
    (fuel: Nat)
      → (tokens: List Sql.Written.Token)
      → Result (List Sql.Written.Atom, List Sql.Written.Token) Sql.Written.Fault
  | Zero, tokens => Sql.Written.expected "a condition" tokens
  | Succ fuel, tokens =>
    if wanted then
      match tokens with
        | [Word _ "not", ..rest] => Sql.Written.tests True depth found fuel rest
        | [Sign _ "(", ..rest] => Sql.Written.tests True (depth + 1) found fuel rest
        | _ =>
          let (left, afterLeft) <- Sql.Written.ref tokens
          match afterLeft with
            | [Word _ "is", Word _ "null", ..rest] => Sql.Written.tests False depth [Nullity left, ..found] fuel rest
            | [Word _ "is", Word _ "not", Word _ "null", ..rest] =>
              Sql.Written.tests False depth [Nullity left, ..found] fuel rest
            | [Sign _ sign, ..afterSign] =>
              if sign ∈ ["=", "<", ">", "<=", ">=", "<>", "!="] then
                match afterSign with
                  | [Param place number, ..rest] =>
                    Sql.Written.tests False depth [Compare left (OfParam place number), ..found] fuel rest
                  | _ =>
                    let (right, rest) <- Sql.Written.ref afterSign
                    Sql.Written.tests False depth [Compare left (OfRef right), ..found] fuel rest
              else Sql.Written.expected "a comparison" afterLeft
            | _ => Sql.Written.expected "a comparison, `is null` or `is not null`" afterLeft
    else
      match tokens with
        | [Word _ "and", ..rest] => Sql.Written.tests True depth found fuel rest
        | [Word _ "or", ..rest] => Sql.Written.tests True depth found fuel rest
        | [Sign _ ")", ..rest] =>
          match depth with
            | Succ less => Sql.Written.tests False less found fuel rest
            | Zero => Ok (found.reverse, tokens)
        | _ =>
          match depth with
            | Zero => Ok (found.reverse, tokens)
            | Succ _ => Sql.Written.expected "`)`" tokens

--| Read a table and the name it goes by: `parcels`, `parcels p`,
--| `parcels as p`.
def Sql.Written.source: (tokens: List Sql.Written.Token)
      → Result (Sql.Written.Source, List Sql.Written.Token) Sql.Written.Fault
  | [Word at table, ..rest] =>
    if table ∈ Sql.Written.reserved then Sql.Written.expected "a table" [Word at table]
    else
      let afterAs := match rest with
        | [Word _ "as", ..more] => more
        | _ => rest
      match afterAs with
        | [Word _ alias, ..more] =>
          if alias ∈ Sql.Written.reserved then Ok ({ at, table, alias = table }, rest)
          else Ok ({ at, table, alias }, more)
        | _ => Ok ({ at, table, alias = table }, rest)
  | [Sign at "(", .._] => Err { at, problem = "a query in brackets isn't read here: name it with `with`" }
  | tokens => Sql.Written.expected "a table" tokens

--| Read the joins after a `from`.
def Sql.Written.joins: (fuel: Nat)
      → (tokens: List Sql.Written.Token)
      → Result (List Sql.Written.Join, List Sql.Written.Token) Sql.Written.Fault
  | Zero, tokens => Ok ([], tokens)
  | Succ fuel, tokens =>
    let start: Option (Bool, List Sql.Written.Token) :=
      tokens
        |> match some
          | [Word _ "join", ..rest] => (False, rest)
          | [Word _ "inner", Word _ "join", ..rest] => (False, rest)
          | [Word _ "left", Word _ "join", ..rest] => (True, rest)
          | [Word _ "left", Word _ "outer", Word _ "join", ..rest] => (True, rest)
    match start with
      | None => Ok ([], tokens)
      | Some (outer, rest) =>
        let (source, afterSource) <- Sql.Written.source rest
        match afterSource with
          | [Word _ "on", ..afterOn] =>
            let (on, afterTests) <- Sql.Written.tests (wanted := True) (depth := 0) [] fuel afterOn
            let (others, after) <- Sql.Written.joins fuel afterTests
            Ok ([{ outer, source, on }, ..others], after)
          | _ => Sql.Written.expected "`on`" afterSource

--| Read one `select`, up to its `group by`.
def Sql.Written.core (fuel: Nat):
    (tokens: List Sql.Written.Token) → Result (Sql.Written.Core, List Sql.Written.Token) Sql.Written.Fault
  | [Word at "select", ..afterSelect] =>
    let (distinct, afterDistinct) <- match afterSelect with
      | [Word _ "distinct", Word _ "on", Sign _ "(", ..more] =>
        let (refs, afterRefs) <- Sql.Written.refs False fuel more
        match afterRefs with
          | [Sign _ ")", ..rest] => Ok (Some refs, rest)
          | _ => Sql.Written.expected "`)`" afterRefs
      | [Word _ "distinct", ..more] => Ok (Some [], more)
      | _ => Ok (None, afterSelect)
    let (items, afterItems) <- Sql.Written.items fuel afterDistinct
    match afterItems with
      | [Word _ "from", ..afterFrom] =>
        let (from, afterSource) <- Sql.Written.source afterFrom
        let (joins, afterJoins) <- Sql.Written.joins fuel afterSource
        let (tests, afterWhere) <- match afterJoins with
          | [Word _ "where", ..more] => Sql.Written.tests (wanted := True) (depth := 0) [] fuel more
          | _ => Ok ([], afterJoins)
        let (group, afterGroup) <- match afterWhere with
          | [Word _ "group", Word _ "by", ..more] => Sql.Written.refs False fuel more
          | _ => Ok ([], afterWhere)
        Ok ({ at, distinct, items, from, joins, tests, group }, afterGroup)
      | _ => Sql.Written.expected "`,` or `from`" afterItems
  | tokens => Sql.Written.expected "`select`" tokens

--| Read the `select`s after a `union`.
def Sql.Written.unions: (fuel: Nat)
      → (tokens: List Sql.Written.Token)
      → Result (List Sql.Written.Core, List Sql.Written.Token) Sql.Written.Fault
  | Zero, tokens => Ok ([], tokens)
  | Succ fuel, tokens =>
    let start: Option (List Sql.Written.Token) :=
      tokens
        |> match some
          | [Word _ "union", Word _ "all", ..rest] => rest
          | [Word _ "union", ..rest] => rest
    match start with
      | None => Ok ([], tokens)
      | Some rest =>
        let (core, afterCore) <- Sql.Written.core fuel rest
        let (others, after) <- Sql.Written.unions fuel afterCore
        Ok ([core, ..others], after)

--| Read a query: its `select`s, then `order by`, `limit` and the
--| locking clause.
def Sql.Written.body (fuel: Nat) (tokens: List Sql.Written.Token):
    Result (Sql.Written.Body, List Sql.Written.Token) Sql.Written.Fault :=
  let (first, afterFirst) <- Sql.Written.core fuel tokens
  let (rest, afterRest) <- Sql.Written.unions fuel afterFirst
  let (order, afterOrder) <- match afterRest with
    | [Word _ "order", Word _ "by", ..more] => Sql.Written.refs True fuel more
    | _ => Ok ([], afterRest)
  let (limit, afterLimit) <- match afterOrder with
    | [Word _ "limit", Param at number, ..more] => Ok (Some (at, number), more)
    | [Word _ "limit", ..more] => Sql.Written.expected "a parameter after `limit`" more
    | _ => Ok (None, afterOrder)
  match afterLimit with
    | [Word at "for", Word _ "update", Word _ "skip", Word _ "locked", ..after] =>
      Ok ({ first, rest, order, limit, lock = Some at }, after)
    | [Word at "for", Word _ "update", ..after] => Ok ({ first, rest, order, limit, lock = Some at }, after)
    | _ => Ok ({ first, rest, order, limit, lock = None }, afterLimit)

--| Read the queries of a `with`, separated by commas.
def Sql.Written.named: (fuel: Nat)
      → (tokens: List Sql.Written.Token)
      → Result (List (Sql.Written.Source, Sql.Written.Body), List Sql.Written.Token) Sql.Written.Fault
  | Zero, tokens => Sql.Written.expected "a query" tokens
  | Succ fuel, tokens =>
    match tokens with
      | [Word at name, Word _ "as", Sign _ "(", ..inside] =>
        let (body, afterBody) <- Sql.Written.body fuel inside
        match afterBody with
          | [Sign _ ")", Sign _ ",", ..more] =>
            let (others, after) <- Sql.Written.named fuel more
            Ok ([({ at, table = name, alias = name }, body), ..others], after)
          | [Sign _ ")", ..after] => Ok ([({ at, table = name, alias = name }, body)], after)
          | _ => Sql.Written.expected "`)` to end the query" afterBody
      | _ => Sql.Written.expected "`name as (`" tokens

--| Read a statement's text, or say what isn't read and where.
def Sql.Written.read (text: Text): Result Sql.Written.Statement Sql.Written.Fault :=
  let tokens := Sql.Written.tokens text
  let fuel := tokens.length
  match (Sql.Written.strange tokens).orElse (Sql.Written.cut tokens) with
    | Some fault => Err fault
    | None =>
      let (named, afterNamed) <- match tokens with
        | [Word _ "with", ..rest] => Sql.Written.named fuel rest
        | _ => Ok ([], tokens)
      let (body, after) <- Sql.Written.body fuel afterNamed
      match after with
        | [Finish _] => Ok { named, body }
        | _ => Sql.Written.expected "the end of the statement" after

--| One more row of the table of edit distances: `left` is the entry
--| before, `diagonal` the one above it.
def Sql.Written.distanceRow (char: Char) (left diagonal: Nat): (other: List Char) → (above: List Nat) → List Nat
  | [next, ..other], [up, ..above] =>
    let here := Nat.min (Nat.min (up + 1) (left + 1)) (diagonal + (if char == next then 0 else 1))
    [here, ..Sql.Written.distanceRow char here up other above]
  | _, _ => []

--| How many single-character changes turn one name into the other.
def Sql.Written.distance (one other: Text): Nat :=
  let last := one.toList.foldLeft (0 ..= other.length) (row char =>
    match row with
      | [first, ..above] => [first + 1, ..Sql.Written.distanceRow char (first + 1) first other.toList above]
      | [] => [])
  last.last.getOr 0

--| The name nearest a misspelt one, as the end of a message; nothing
--| when there is none to offer.
def Sql.Written.nearest (name: Text) (names: List Text): Text := match names.minBy (Sql.Written.distance name) with
  | Some best => "; the nearest is ${best}"
  | None => ""

--| A column a statement can name at some place: the name its table goes
--| by there, and the column. `leftOver` are the columns of that table that
--| the program leaves to older versions of itself ([`Sql.Schema.asUsedBy`]).
type Sql.Written.Bound = {
  qualifier: Text,
  column: Sql.Schema.Column,
  leftOver: List Text := []
}

--| A parameter's use: where, its number, the kind the statement needs
--| of it, and what it is used with, for a message.
type Sql.Written.Use = { at: Nat, number: Nat, kind: Sql.Kind, beside: Text }

--| The column a reference means among those in reach, or the fault: no
--| such column (with the nearest name), one that the program leaves over, or
--| one in two tables.
def Sql.Written.Ref.bound (ref: Sql.Written.Ref) (scope: List Sql.Written.Bound):
    Result Sql.Written.Bound Sql.Written.Fault :=
  let named := scope.filter (bound =>
    bound.column.name == ref.name
      && (match ref.qualifier with
        | Some qualifier => qualifier == bound.qualifier
        | None => True))
  match named with
    | [bound] => Ok bound
    | [] =>
      let reach := match ref.qualifier with
        | Some qualifier => scope.filter (.qualifier == qualifier)
        | None => scope
      if reach.any (bound => ref.name ∈ bound.leftOver) then
        Err {
          at = ref.at,
          problem = "the column ${ref.shown} is left over: a migration will drop it, and this statement would then fail"
        }
      else
        Err { at = ref.at, problem = "no column ${ref.shown}${Sql.Written.nearest ref.name (reach.map .column.name)}" }
    | _ =>
      Err { at = ref.at, problem = "the column ${ref.name} is in more than one table here: write table.${ref.name}" }

--| The tables a statement can name: the schema's, and the `with`
--| queries read so far. `leftOver` has the columns of the schema's tables
--| that the program leaves over.
type Sql.Written.Known = {
  tables: List (Text, List Sql.Schema.Column),
  leftOver: List (Text, List Text) := []
}

--| A source's columns, under the name it goes by; all of them may be
--| null when it is the far side of a `left join`.
def Sql.Written.Source.bounds (source: Sql.Written.Source) (known: Sql.Written.Known) (outer: Bool):
    Result (List Sql.Written.Bound) Sql.Written.Fault :=
  match known.tables.lookup source.table with
    | Some columns =>
      let leftOver := (known.leftOver.lookup source.table).getOr []
      Ok
        (columns.map (column =>
          { qualifier = source.alias, column = { column | nullable = column.nullable || outer }, leftOver }))
    | None =>
      Err {
        at = source.at,
        problem = "no table ${source.table}${Sql.Written.nearest source.table (known.tables.map .fst)}"
      }

--| The parameters a condition's tests use, each with the kind of the
--| column it is compared with; or the fault of a column not in reach, or
--| two columns of different kinds compared.
def Sql.Written.Atom.uses: (atom: Sql.Written.Atom)
      → (scope: List Sql.Written.Bound)
      → Result (List Sql.Written.Use) Sql.Written.Fault
  | Nullity ref, scope => (ref.bound scope).map (_ => [])
  | Compare left (OfParam at number), scope => (left.bound scope).map (bound =>
    [{ at, number, kind = bound.column.kind, beside = "${bound.qualifier}.${bound.column.name}" }])
  | Compare left (OfRef right), scope =>
    let one <- left.bound scope
    let other <- right.bound scope
    if one.column.kind == other.column.kind then Ok []
    else
      Err {
        at = right.at,
        problem = "${left.shown} is ${one.column.kind.name} and ${right.shown} is ${other.column.kind.name}: they can't be compared"
      }

--| Every use of a parameter in some tests.
def Sql.Written.usesOf (scope: List Sql.Written.Bound) (tests: List Sql.Written.Atom):
    Result (List Sql.Written.Use) Sql.Written.Fault :=
  (Result.traverse tests (.uses scope)).map .concat

--| The columns in reach after each join, and the parameters the joins'
--| conditions use.
def Sql.Written.joined (known: Sql.Written.Known):
    (joins: List Sql.Written.Join)
      → (scope: List Sql.Written.Bound)
      → (uses: List Sql.Written.Use)
      → Result (List Sql.Written.Bound, List Sql.Written.Use) Sql.Written.Fault
  | [], scope, uses => Ok (scope, uses)
  | [join, ..rest], scope, uses =>
    let more <- join.source.bounds known join.outer
    let found <- Sql.Written.usesOf (scope ++ more) join.on
    Sql.Written.joined known rest (scope ++ more) (uses ++ found)

--| Check each column of a window.
def Sql.Written.Window.check (window: Sql.Written.Window) (scope: List Sql.Written.Bound):
    Result () Sql.Written.Fault :=
  (Result.traverse (window.partition ++ window.order) (.bound scope)).map (_ => ())

--| Whether an expression is a total over a group, not over a window.
def Sql.Written.Expr.totals: (expr: Sql.Written.Expr) → Bool := matches
  | Count _ None
  | Extreme _ _ _ None

--| Whether an expression is over a window.
def Sql.Written.Expr.windowed: (expr: Sql.Written.Expr) → Bool := matches
  | Count _ (Some _)
  | Extreme _ _ _ (Some _)
  | Rank _ _ _

--| The column an item gives: its name, kind and whether it may be null.
--| `grouped` says the `select` gives one row a group; `group` is the
--| columns of its `group by`.
--|
--| A `min` or `max` may be null when its column may, or when it is over
--| no rows: without `group by` there may be none. Over a window it is
--| said to be nullable always, the careful answer.
def Sql.Written.Item.column (item: Sql.Written.Item) (scope: List Sql.Written.Bound)
    (grouped: Bool) (group: List Sql.Written.Bound):
    Result Sql.Schema.Column Sql.Written.Fault :=
  match item.expr with
    | Plain ref =>
      let bound <- ref.bound scope
      if grouped
        && !(group.any (other => other.qualifier == bound.qualifier && other.column.name == bound.column.name)) then
        Err { at = ref.at, problem = "${ref.shown} must be in `group by` or inside `count`, `min` or `max`" }
      else Ok { bound.column | name = item.alias.getOr bound.column.name }
    | Count at over =>
      let checked <- match over with
        | Some window =>
          if grouped then Err { at, problem = "a window function beside `group by` or a total isn't read" }
          else window.check scope
        | None => Ok ()
      Ok { name = item.alias.getOr "count", kind = IntegerKind, nullable = False }
    | Extreme at function ref over =>
      let bound <- ref.bound scope
      let checked <- match over with
        | Some window =>
          if grouped then Err { at, problem = "a window function beside `group by` or a total isn't read" }
          else window.check scope
        | None => Ok ()
      Ok {
        name = item.alias.getOr function,
        kind = bound.column.kind,
        nullable = bound.column.nullable || over.isSome || group.isEmpty
      }
    | Rank at function window =>
      if grouped then Err { at, problem = "a window function beside `group by` or a total isn't read" }
      else
        let checked <- window.check scope
        Ok { name = item.alias.getOr function, kind = IntegerKind, nullable = False }

--| What a `select` was found to be: the columns in reach in it, the
--| columns it gives, and the parameters it uses.
type Sql.Written.Found = {
  scope: List Sql.Written.Bound,
  columns: List Sql.Schema.Column,
  uses: List Sql.Written.Use
}

--| Check one `select` against the tables it can name.
def Sql.Written.Core.found (core: Sql.Written.Core) (known: Sql.Written.Known):
    Result Sql.Written.Found Sql.Written.Fault :=
  let start <- core.from.bounds known False
  let (scope, joinUses) <- Sql.Written.joined known core.joins start []
  let testUses <- Sql.Written.usesOf scope core.tests
  let group <- Result.traverse core.group (.bound scope)
  let distinct <- Result.traverse (core.distinct.getOr []) (.bound scope)
  let grouped := !core.group.isEmpty || core.items.any .expr.totals
  let columns <- Result.traverse core.items (.column scope grouped group)
  Ok { scope, columns, uses = joinUses ++ testUses }

--| Whether a `select` may be locked with `for update`: its rows must be
--| rows of its tables, so it has no `distinct`, `group by`, total or
--| window function.
def Sql.Written.Core.lockable (core: Sql.Written.Core): Bool :=
  core.distinct.isNone && core.group.isEmpty && !(core.items.any (item => item.expr.totals || item.expr.windowed))

--| The fault of a later `select` of a `union` whose columns differ from
--| the first's in number or kind.
def Sql.Written.unionFault (at: Nat):
    (place: Nat) → (first: List Sql.Schema.Column) → (later: List Sql.Schema.Column) → Option Sql.Written.Fault
  | _, [], [] => None
  | place, [one, ..first], [other, ..later] =>
    if one.kind == other.kind then Sql.Written.unionFault at (place + 1) first later
    else
      Some {
        at,
        problem = "column ${place} of this `select` (${other.name}) is ${other.kind.name}, and of the first (${one.name}) is ${one.kind.name}"
      }
  | _, _, _ => Some { at, problem = "this `select` and the first of the `union` give different numbers of columns" }

--| The columns of a `union`: the first `select`'s names, each column
--| nullable if it is in any of them.
def Sql.Written.united (known: Sql.Written.Known):
    (rest: List Sql.Written.Core)
      → (columns: List Sql.Schema.Column)
      → (uses: List Sql.Written.Use)
      → Result (List Sql.Schema.Column, List Sql.Written.Use) Sql.Written.Fault
  | [], columns, uses => Ok (columns, uses)
  | [core, ..rest], columns, uses =>
    let found <- core.found known
    match Sql.Written.unionFault core.at 1 columns found.columns with
      | Some fault => Err fault
      | None =>
        Sql.Written.united known rest
          (columns.zipWith found.columns (one other => { one | nullable = one.nullable || other.nullable }))
          (uses ++ found.uses)

--| Check a query: the columns it gives and the parameters it uses.
--|
--| `order by` names a column the query gives, or, when there is no
--| `union`, one in reach of its `select`. A `distinct on` must be the
--| start of the `order by`, as PostgreSQL asks. `for update` is refused
--| where PostgreSQL refuses it.
def Sql.Written.Body.found (body: Sql.Written.Body) (known: Sql.Written.Known):
    Result (List Sql.Schema.Column, List Sql.Written.Use) Sql.Written.Fault :=
  let first <- body.first.found known
  let (columns, uses) <- Sql.Written.united known body.rest first.columns first.uses
  let given := columns.map (column => { qualifier = "", column })
  let ordered <- Result.traverse body.order (ref =>
    if ref.qualifier.isNone && columns.any (.name == ref.name) then ref.bound given
    else if body.rest.isEmpty then ref.bound first.scope
    else
      Err {
        at = ref.at,
        problem = "`order by` after a `union` names a column the `union` gives; ${ref.shown} is not one${Sql.Written.nearest ref.name (columns.map .name)}"
      })
  let leading := (body.first.distinct.getOr []).map .shown
  let limitUses: List Sql.Written.Use := match body.limit with
    | Some (at, number) => [{ at, number, kind = IntegerKind, beside = "limit" }]
    | None => []
  if !body.order.isEmpty && !(leading == (body.order.take leading.length).map .shown) then
    Err {
      at = (body.order.map .at).head.getOr 0,
      problem = "`order by` must begin with the columns of `distinct on`: ${leading.joinWith ", "}"
    }
  else
    match body.lock with
      | Some at =>
        if body.rest.isEmpty && body.first.lockable then Ok (columns, uses ++ limitUses)
        else
          Err {
            at,
            problem = "`for update` can't be used with `union`, `distinct`, `group by`, a total or a window function"
          }
      | None => Ok (columns, uses ++ limitUses)

--| Check the `with` queries in order, each seeing those before it.
def Sql.Written.namedFound: (named: List (Sql.Written.Source, Sql.Written.Body))
      → (known: Sql.Written.Known)
      → (uses: List Sql.Written.Use)
      → Result (Sql.Written.Known, List Sql.Written.Use) Sql.Written.Fault
  | [], known, uses => Ok (known, uses)
  | [(source, body), ..rest], known, uses =>
    match body.lock with
      | Some at => Err { at, problem = "`for update` inside a `with` query isn't read" }
      | None =>
        let (columns, found) <- body.found known
        Sql.Written.namedFound rest
          {
            tables = [(source.table, columns), ..known.tables],
            leftOver = known.leftOver.filter (.fst != source.table)
          }
          (uses ++ found)

--| Check a statement against a schema: the columns it gives and the
--| parameters it uses.
def Sql.Written.Statement.found (statement: Sql.Written.Statement) (schema: Sql.Schema):
    Result (List Sql.Schema.Column, List Sql.Written.Use) Sql.Written.Fault :=
  let (known, uses) <- Sql.Written.namedFound statement.named
    {
      tables = schema.tables.map (table => (table.name, table.columns)),
      leftOver = schema.tables.map (table => (table.name, table.leftOver))
    }
    []
  let (columns, found) <- statement.body.found known
  Ok (columns, uses ++ found)

--| The values a statement is given: the kind of each parameter, `$1`
--| first, and how a value of `a` is written as them. Found from the type
--| by [`Sql.written`]: `()` for none, a type a column can hold for one, a
--| pair for the parameters of one and then of the other. By hand it is
--| built with [`Sql.Given.none`], [`Sql.Given.one`] and
--| [`Sql.Given.and`].
interface Sql.Given (a: Type) = {
  kinds: List Sql.Kind,
  write: a → List Sql.Value
}

--| No parameters.
def Sql.Given.none: Sql.Given () := { kinds = [], write = _ => [] }

--| One parameter, of a type a column can hold.
def Sql.Given.one [auto stored: Sql.Stored a]: Sql.Given a := { kinds = [stored.kind], write = x => [stored.write x] }

--| The parameters of one, then of the other, given as a pair.
def Sql.Given.and (first: Sql.Given a) (second: Sql.Given b): Sql.Given (a, b) :=
  { kinds = first.kinds ++ second.kinds, write = pair => first.write pair.fst ++ second.write pair.snd }

instance Sql.Given.unit: Sql.Given () := Sql.Given.none

instance Sql.Given.text: Sql.Given Text := Sql.Given.one

instance Sql.Given.nat: Sql.Given Nat := Sql.Given.one

instance Sql.Given.int: Sql.Given Int := Sql.Given.one

instance Sql.Given.safeNat: Sql.Given SafeNat := Sql.Given.one

instance Sql.Given.safeInt: Sql.Given SafeInt := Sql.Given.one

instance Sql.Given.bool: Sql.Given Bool := Sql.Given.one

instance Sql.Given.instant: Sql.Given Instant := Sql.Given.one

instance Sql.Given.date: Sql.Given Date := Sql.Given.one

instance Sql.Given.option [auto plain: Sql.Plain a]: Sql.Given (Option a) := Sql.Given.one

instance Sql.Given.pair [auto first: Sql.Given a] [auto second: Sql.Given b]: Sql.Given (a, b) := first.and second

--| A query written as SQL text: the text, the types of its parameters,
--| and how a row of its answer is made into `row`, as a table says it
--| ([`Sql.Shape`]). The names in the shape are the names of the answer's
--| columns. It is run only as a [`Sql.Checked`].
type Sql.Written (input: Type) (row: Type) = {
  text: Text,
  given: Sql.Given input,
  shape: Sql.Shape row row
}

--| A fault in words: what is wrong first, so that a shortened message
--| keeps it, then the place and the statement.
def Sql.Written.Fault.words (fault: Sql.Written.Fault) (text: Text): Text :=
  "${fault.problem}: at character ${fault.at}, before `${text.drop fault.at |> .take 12}`, in \"${text}\""

--| A fault at a place, in words.
def Sql.Written.faultAt (text: Text) (at: Nat) (problem: Text): Text := Sql.Written.Fault.words { at, problem } text

--| The faults of the parameters: one used with a column of another kind
--| than it is given, one the statement uses and isn't given, one given
--| and not used.
def Sql.Written.givenFaults (text: Text) (kinds: List Sql.Kind) (uses: List Sql.Written.Use): List Text :=
  uses.filterMap (use =>
    match kinds.get (use.number - 1) with
      | Some kind =>
        if use.number == 0 then Some (Sql.Written.faultAt text use.at "parameters are numbered from `$1`")
        else if kind == use.kind then None
        else
          Some
            (Sql.Written.faultAt text use.at
              "`$${use.number}` is used with ${use.beside}, ${use.kind.name}, and is given ${kind.name}")
      | None =>
        Some
          (Sql.Written.faultAt text use.at
            "`$${use.number}` is used with ${use.beside}, and the statement is given ${kinds.length} values"))
    ++ (1 ..= kinds.length).filterMap (number =>
      if uses.any (.number == number) then None else Some "`$${number}` is given and never used: in \"${text}\"")

--| The faults of the result: how the columns the statement gives differ
--| from the shape's, by place.
def Sql.Written.shapeFaults (text: Text):
    (place: Nat) → (columns: List Sql.Schema.Column) → (fields: List (Sql.Field row)) → List Text
  | _, [], [] => []
  | place, [column, ..columns], [field, ..fields] =>
    [
      if column.name
        != field.name => "column ${place} of the answer is named ${column.name}, and the record reads ${field.name} there: in \"${text}\"",
      if column.kind
        != field.kind => "column ${place} of the answer (${column.name}) is ${column.kind.name}, and is read as ${field.kind.name}: in \"${text}\"",
      if column.nullable
        && !field.nullable => "column ${place} of the answer (${column.name}) may be null, so its type here must be an Option: in \"${text}\""
    ]
      ++ Sql.Written.shapeFaults text (place + 1) columns fields
  | _, columns, fields => [
    "the answer has ${columns.length} more columns than the record reads, and the record ${fields.length} more than the answer: in \"${text}\""
  ]

--| What is wrong with a written statement against a schema, in words:
--| empty when it is read whole, every table and column is the schema's,
--| each parameter is given the kind it is used as, and the answer's
--| columns are the shape's by name, kind and whether they may be null.
--| Each fault says the statement, the place in it, and for a misspelt
--| name the nearest one.
--|
--| Against [`Sql.Schema.asUsedBy`] a column that the program leaves over
--| ([`Sql.Described.withLeftOver`]) is a fault too, and is said to be one.
def Sql.Written.faults (written: Sql.Written input row) (schema: Sql.Schema): List Text :=
  match Sql.Written.read written.text with
    | Err fault => [fault.words written.text]
    | Ok statement =>
      match statement.found schema with
        | Err fault => [fault.words written.text]
        | Ok (columns, uses) =>
          Sql.Written.givenFaults written.text written.given.kinds uses
            ++ Sql.Written.shapeFaults written.text 1 columns written.shape.fields

--| A written statement with the proof that it has no fault against the
--| schema: `{ written = …, fits = byDecision }`. This is what is run. A
--| text made while the program runs can't be made one this way, since
--| `byDecision` needs the text; it can only pass the same check as it
--| runs (`if written.faults schema == [] then …`), and then still gives
--| its values apart.
type Sql.Checked (schema: Sql.Schema) (input: Type) (row: Type) = {
  written: Sql.Written input row,
  fits: written.faults schema = []
}

--| The text as a written statement, its parameters' kinds found from
--| `input`; `shape` says how the answer's columns make a `row`.
--|
--|   import Std (Sql, byDecision)
--|   import Std.Sql.Kind (IntegerKind, TextKind)
--|
--|   def schema: Sql.Schema := {
--|     tables = [
--|       {
--|         name = "events",
--|         columns = [
--|           { name = "id", kind = IntegerKind, nullable = False },
--|           { name = "parcel", kind = IntegerKind, nullable = False },
--|           { name = "kind", kind = TextKind, nullable = False }
--|         ],
--|         key = ["id"],
--|         unique = [],
--|         references = []
--|       }
--|     ]
--|   }
--|
--|   type Latest = { parcel: Nat, kind: Text }
--|
--|   def latest: Sql.Checked schema () Latest := {
--|     written = Sql.written "select distinct on (parcel) parcel, kind from events order by parcel, id desc"
--|       (Sql.Shape.of ((parcel: Nat) (kind: Text) => { parcel, kind }) |> .column "parcel" .parcel |> .column "kind" .kind),
--|     fits = byDecision
--|   }
def Sql.written [auto given: Sql.Given input] (text: Text) (shape: Sql.Shape row row): Sql.Written input row :=
  { text, given, shape }

--| What is sent: the text, and the values apart.
def Sql.Checked.statement [schema: Sql.Schema] (checked: Sql.Checked schema input row) (values: input): Sql.Statement :=
  { text = checked.written.text, values = checked.written.given.write values }

--| Read one row of the answer, as [`Sql.Table.read`] does: each cell's
--| name and type number are checked again as it is read.
def Sql.Checked.read [schema: Sql.Schema]
    (checked: Sql.Checked schema input row) (cells: List Sql.Cell):
    Result row Sql.Unread :=
  match checked.written.shape.read "the statement" cells with
    | Err unread => Err unread
    | Ok (r, []) => Ok r
    | Ok (_, [extra, .._]) => Err { table = "the statement", column = extra.name, wrong = Extra }

--| Read a database's answer: its heading and its rows.
def Sql.Checked.answer [schema: Sql.Schema]
    (checked: Sql.Checked schema input row)
    (heading: List (Text, Nat)) (rows: List (List (Option Text))):
    Result (List row) Sql.Unread :=
  Result.traverse rows (values =>
    match Sql.Cell.zip heading values with
      | Some cells => checked.read cells
      | None => Err { table = "the statement", column = "", wrong = Sql.Wrong.NoColumn })

--| The shape with the next column of an answer: its name there, and the
--| field of the record it fills. For the result of a written statement,
--| which has no table's columns to use.
def Sql.Shape.column [auto stored: Sql.Stored a] (shape: Sql.Shape row (a → f)) (name: Text) (get: row → a):
    Sql.Shape row f :=
  shape.withColumn { name, get, put = r _ => r }

--| A schema of two tables, for the tests of written statements.
def Sql.Written.exampleSchema: Sql.Schema := {
  tables = [
    {
      name = "pairs",
      columns = [
        { name = "a", kind = IntegerKind, nullable = False },
        { name = "b", kind = IntegerKind, nullable = True }
      ],
      key = ["a"],
      unique = [["b"]],
      references = []
    },
    {
      name = "labels",
      columns = [
        { name = "a", kind = IntegerKind, nullable = False },
        { name = "label", kind = Sql.Kind.TextKind, nullable = False }
      ],
      key = ["a"],
      unique = [],
      references = []
    }
  ]
}

--| The first fault of a statement's text against the example schema,
--| read as giving the columns `a` and `b` of `pairs` and taking one
--| whole number.
def Sql.Written.exampleFault (text: Text): Option Text :=
  let written: Sql.Written Nat Sql.Example.Pair := { text, given = Sql.Given.one, shape = Sql.Example.table.shape }
  (written.faults Sql.Written.exampleSchema).head

test "Sql.Written: a text is read into tokens with their places" :=
  Sql.Written.tokens "SELECT a,b FROM pairs WHERE a<=$1"
    == [
      Word 0 "select",
      Word 7 "a",
      Sign 8 ",",
      Word 9 "b",
      Word 11 "from",
      Word 16 "pairs",
      Word 22 "where",
      Word 28 "a",
      Sign 29 "<=",
      Param 31 1,
      Finish 33
    ]

test "Sql.Written: statements that fit" :=
  ["select a, b from pairs where a = $1",
        "select p.a, p.b from pairs as p join labels l on l.a = p.a where not (p.a < $1 or p.b is null) and l.a <> $1",
        "select distinct on (a) a, b from pairs where a >= $1 order by a, b desc nulls last",
        "select a, b from pairs where a = $1 union all select a, b from pairs where b = $1 order by a limit $1",
        "with low as (select a, b from pairs where a < $1), lower as (select a, b from low) select a, b from lower",
        "select a, b from pairs where a = $1 order by a limit $1 for update skip locked",
        "select a, max(b) as b from pairs where a > $1 group by a",
        "with ranked as (select a, b, rank() over (partition by b order by a) as place from pairs) select a, b from ranked where place = $1"].filterMap
      Sql.Written.exampleFault
    == []

test "Sql.Written: a fault says the place, the statement and the nearest name" :=
  Sql.Written.exampleFault "select a, bb from pairs where a = $1"
    == Some
        "no column bb; the nearest is b: at character 10, before `bb from pair`, in \"select a, bb from pairs where a = $1\""
    ∧ Sql.Written.exampleFault "select a, b from pears where a = $1"
      == Some
          "no table pears; the nearest is pairs: at character 17, before `pears where `, in \"select a, b from pears where a = $1\""

test "Sql.Written: a column that is left over can't be named, and the fault says why" :=
  let schema := Sql.Written.exampleSchema.leaving "labels" "label"
  let fault := (text: Text) =>
    ({ text, given = Sql.Given.one, shape = Sql.Example.table.shape }: Sql.Written Nat Sql.Example.Pair).faults schema
      |> .head
      |> .map (fault => (fault.splitList ',').head.getOr fault)
  let said := "is left over: a migration will drop it"
  fault "select p.a, p.b from pairs p join labels l on l.a = p.a where l.a = $1" == None
    ∧ fault "select p.a, p.b from pairs p join labels l on l.a = p.a where p.a = $1 order by l.label"
      == Some "the column l.label ${said}"
    ∧ fault "select a, b from pairs where label = $1" == Some "no column label; the nearest is a: at character 29"
    ∧ fault "with labels as (select a, b from pairs) select a, b from labels where label = $1"
      == Some "no column label; the nearest is a: at character 70"

test "Sql.Written: what a statement gives and takes is checked" :=
  ["select a, b from pairs p join labels l on l.label = p.a where p.a = $1", "select a, a from pairs where a = $1",
    "select a, b from pairs", "select a, b from pairs where a = $2", "select a, min(b) from pairs where a = $1",
    "select l.a, p.b from labels l left join pairs p on p.a = l.a where l.label = $1",
    "select a, b from pairs where a = $1 union select a, label from labels"].map
    (text => (Sql.Written.exampleFault text).isSome)
    == [True, True, True, True, True, True, True]

test "Sql.Written: two names that PostgreSQL would take for one are refused, and one long name isn't" :=
  let long := "low".repeat 21
  Sql.Written.exampleFault "with ${long}x as (select a, b from pairs where a = $1) select a, b from ${long}x" == None
    ∧ (Sql.Written.exampleFault
      "with ${long} as (select a, b from pairs where a = $1), ${long}x as (select a, b from pairs) select a, b from ${long}").map
      (.startsWith
        "PostgreSQL cuts a name at 63 bytes, so ${long}x and ${long} are one: write a shorter name: at character 111")
      == Some True

test "Sql.Written: what isn't read is refused, never passed on" :=
  ["select * from pairs where a = $1", "select a, b from pairs where a = 1",
    "select a, b from pairs where a = $1 and b = 'x'",
    "select a, b from pairs where a in (select a from labels) and a = $1",
    "select a, b from (select a, b from pairs) p where a = $1",
    "select a, sum(b) as b from pairs where a = $1 group by a",
    "select a, b from pairs where a = $1 group by a having count(*) > $1",
    "select a, b from pairs where a = $1; delete from pairs", "select a, b from pairs where a = $1 -- and more",
    "delete from pairs where a = $1", "select a, b from pairs natural join labels where a = $1",
    "select a, b from pairs where a = $1 offset $1", "select a, coalesce(b, a) as b from pairs where a = $1", ""].map
    (text => (Sql.Written.exampleFault text).isSome)
    == [True, True, True, True, True, True, True, True, True, True, True, True, True, True]

--| For this library's tests: a statement made with [`Sql.written`], its
--| two parameters found from the pair.
def Sql.Written.exampleText: Sql.Checked Sql.Written.exampleSchema (Nat, Nat) Sql.Example.Pair :=
  { written = Sql.written "select a, b from pairs where a >= $1 and a < $2" Sql.Example.table.shape, fits = byDecision }

test "Sql.written: the parameters' kinds come from the type, and the values travel apart" :=
  Sql.Written.exampleText.statement (2, 5)
    == { text = "select a, b from pairs where a >= $1 and a < $2", values = [Sql.Value.Whole 2, Sql.Value.Whole 5] }
