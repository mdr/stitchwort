namespace Tiny.Proofs
import Std (byDecision, Bool, List, Nat, Option, Parse, Text)
import Std.Parse (Located, OperatorTree)
import Std.Parse.Associativity (LeftAssociative)
import Tiny (..)
import Tiny.Spec (..)

theorem mapSplit ∀ (f: a → b) (read: List a) (xs ys: List b)
    (h: read.map f = xs ++ ys):
    ∃ (front back: List a) => read = front ++ back ∧ front.map f = xs ∧ back.map f = ys :=
  match xs with
    | [] => ([], read, byComputing, byComputing, h)
    | [x, ..more] =>
      match read with
        | [item, ..rest] =>
          let first: f item = x := cases
          let others: rest.map f = more ++ ys := cases
          let (front, back, whole, frontIs, backIs) := mapSplit f rest more ys others
          ([item, ..front], back, (rewrite whole), (rewrite first, frontIs), backIs)

theorem mapOne ∀ (f: a → b) (read: List a) (x: b) (h: read.map f = [x]): ∃ (item: a) => read = [item] ∧ f item = x :=
  match read with | [item] => (item, byComputing, cases)

def Written (read: List (Located Token)) (tokens: List Token): Prop := read.map .value = tokens

--| A nested expression is read where it is written and no operator follows.
def Expected (read rest: List (Located Token)) (e: Expr): Prop :=
  Written read e.tokens ∧ Parse.operatorAhead levels 0 rest = False

def NestedRuns (self: () → {Parse (Located Token)} Expr) (limit: Nat): Prop :=
  ∀ (read rest: List (Located Token)) (e: Expr) => Expected read rest e
    → read.length < limit
    → Parse.Runs self read rest e

theorem keyRuns ∀ (text: Text) (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key text):
    Parse.Runs (() => key text) [item] rest () :=
  let same: (Key text == Key text) = True := (byComputing: Key text = Key text)
  Parse.runsOne _ (isKey text) item () rest (rewrite is, same)

theorem notKey ∀ (text other: Text) (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key other)
    (differ: (Key other == Key text) = False):
    Parse.Declines (() => key text) [item, ..rest] :=
  Parse.declinesOne _ (isKey text) item rest (rewrite is, differ)

theorem notSimple ∀ (text: Text) (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key text)
    (symbol: simpleAtom { value = Key text, offset = item.offset, length = item.length } = None):
    Parse.Declines (() => Parse.one "an operand" simpleAtom) [item, ..rest] :=
  Parse.declinesOne _ simpleAtom item rest
    (match item with | { value, offset, length } => rewrite (is: value = Key text) then symbol)

theorem closes ∀ (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key ")"):
    Parse.operatorAhead levels 0 [item, ..rest] = False :=
  match item with | { value, offset, length } => rewrite (is: value = Key ")")

theorem notNegative ∀ (text: Text) (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key text)
    (differ: (Key text == Key "-") = False):
    Parse.Declines negative [item, ..rest] :=
  Parse.declinesBind
    (() => key "-")
    (_ =>
      let n := Parse.one "a number" numberOf
      Lit (Number (-n.toInt)))
    [item, ..rest]
    (notKey "-" text item rest is differ)

theorem simpleRuns ∀ (self: () → {Parse (Located Token)} Expr) (e: Expr)
    (item: Located Token) (rest: List (Located Token))
    (selects: simpleAtom item = Some e):
    Parse.Runs (() => atom self) [item] rest e :=
  Parse.runsOneOfFirst
    (() => Parse.one "an operand" simpleAtom)
    [negative, () => brackets self] _ _ _
    (Parse.runsOne _ simpleAtom item e rest selects)

theorem nestedLess ∀ (self: () → {Parse (Located Token)} Expr) (few many: Nat)
    (nested: NestedRuns self many)
    (less: few ≤ many):
    NestedRuns self few :=
  read rest e expected short => nested read rest e expected arithmetic

theorem valueRuns ∀ (self: () → {Parse (Located Token)} Expr) (v: Value) (read rest: List (Located Token))
    (written: Written read v.tokens):
    Parse.Runs (() => atom self) read rest (Lit v) :=
  match v with
    | Truth True =>
      let (item, only, is) := mapOne .value read (Key "true") written
      rewrite only then
        simpleRuns self
          (Lit (Truth True))
          item
          rest
          (match item with | { value, .. } => rewrite (is: value = Key "true"))
    | Truth False =>
      let (item, only, is) := mapOne .value read (Key "false") written
      rewrite only then
        simpleRuns self
          (Lit (Truth False))
          item
          rest
          (match item with | { value, .. } => rewrite (is: value = Key "false"))
    | Number n =>
      match below: n < 0 with
        | False =>
          let (item, only, is) := mapOne .value read (Num n.natAbs) written
          let same: n.natAbs.toInt = n := arithmetic
          rewrite only then
            simpleRuns self
              (Lit (Number n))
              item
              rest
              (match item with | { value, .. } => rewrite (is: value = Num n.natAbs), same)
        | True =>
          match read with
            | [minus, ..others] =>
              let isMinus: minus.value = Key "-" := cases
              let (item, only, is) := mapOne .value others (Num n.natAbs) cases
              let same: -n.natAbs.toInt = n := arithmetic
              rewrite only then
                Parse.runsOneOfNext
                  (() => Parse.one "an operand" simpleAtom)
                  negative
                  [() => brackets self] _ _ _
                  (notSimple "-" minus _ isMinus byComputing)
                  (Parse.runsOneOfFirst negative
                    [() => brackets self] _ _ _
                    (Parse.runsOnThen
                      (keyRuns "-" minus _ isMinus)
                      (rewrite <- same then
                        Parse.runsOnMap
                          (m => Lit (Number (-m.toInt)))
                          (Parse.runsOne _ numberOf item n.natAbs rest
                            (match item with | { value, .. } => rewrite (is: value = Num n.natAbs))))))

theorem atomDeclines ∀ (self: () → {Parse (Located Token)} Expr) (text: Text)
    (item: Located Token) (rest: List (Located Token))
    (is: item.value = Key text)
    (simple: simpleAtom { value = Key text, offset = item.offset, length = item.length } = None)
    (minus: (Key text == Key "-") = False)
    (open: (Key text == Key "(") = False):
    Parse.Declines (() => atom self) [item, ..rest] :=
  Parse.declinesOneOf [() => Parse.one "an operand" simpleAtom, negative, () => brackets self] [item, ..rest] (
    notSimple text item rest is simple,
    notNegative text item rest is minus,
    Parse.declinesBind
      (() => key "(")
      (_ =>
        let inner := self()
        key ")"
        inner)
      [item, ..rest]
      (notKey "(" text item rest is open),
    byComputing
  )

theorem bracketsRun ∀ (self: () → {Parse (Located Token)} Expr) (e: Expr) (read rest: List (Located Token))
    (written: Written read (bracketed e.tokens))
    (nested: NestedRuns self read.length):
    Parse.Runs (() => atom self) read rest e :=
  match read with
    | [open, ..others] =>
      let isOpen: open.value = Key "(" := cases
      let (inner, last, split, innerIs, lastIs) := mapSplit .value others e.tokens [Key ")"] cases
      let (close, only, isClose) := mapOne .value last (Key ")") lastIs
      let shorter: inner.length < [open, ..others].length :=
        rewrite split then arithmetic [List.lengthAppend inner last]
      let run: Parse.Runs (() => brackets self) [open, ..inner ++ [close]] rest e :=
        rewrite List.appendAssoc inner [close] rest then
          Parse.runsOnThen
            (keyRuns "(" open _ isOpen)
            (Parse.runsOnThen
              (nested inner [close, ..rest] e (Both innerIs (closes close rest isClose)) shorter)
              (Parse.runsOnMap (_ => e) (keyRuns ")" close rest isClose)))
      rewrite split, only then
        Parse.runsOneOfNext
          (() => Parse.one "an operand" simpleAtom)
          negative
          [() => brackets self]
          [open, ..inner ++ [close]]
          rest
          e
          (notSimple "(" open ((inner ++ [close]) ++ rest) isOpen byComputing)
          (Parse.runsOneOfNext negative
            (() => brackets self)
            []
            [open, ..inner ++ [close]]
            rest
            e
            (notNegative "(" open ((inner ++ [close]) ++ rest) isOpen byComputing)
            (Parse.runsOneOfFirst (() => brackets self) [] [open, ..inner ++ [close]] rest e run))

theorem atomRuns ∀ (self: () → {Parse (Located Token)} Expr) (e: Expr) (read rest: List (Located Token))
    (written: Written read (e.tokensIn True))
    (nested: NestedRuns self read.length):
    Parse.Runs (() => atom self) read rest e :=
  match e with
    | Lit v => valueRuns self v read rest written
    | Var name =>
      let (item, only, is) := mapOne .value read (Name name) written
      rewrite only then
        simpleRuns self (Var name) item rest (match item with | { value, .. } => rewrite (is: value = Name name))
    | _ => bracketsRun self _ read rest written nested

theorem operandRuns ∀ (self: () → {Parse (Located Token)} Expr) (e: Expr) (read rest: List (Located Token))
    (written: Written read (e.tokensIn True))
    (nested: NestedRuns self read.length):
    Parse.Runs (() => operand self) read rest e :=
  Parse.runsOneOfFirst (() => atom self) [() => negation self] _ _ _ (atomRuns self e read rest written nested)

theorem operatorsOfOne ∀ (self: () → {Parse (Located Token)} Expr) (e: Expr) (read rest: List (Located Token))
    (runs: Parse.Runs (() => operand self) read rest e)
    (ends: Parse.operatorAhead levels 0 rest = False):
    Parse.Runs (() => Parse.operators "an operator" levels (() => operand self)) read rest e :=
  Parse.runsOperators "an operator" levels _ (Operand read e) rest byComputing runs ends

theorem operatorsOfTwo ∀ (self: () → {Parse (Located Token)} Expr) (l r: Expr) (symbol: Text) (level: Nat)
    (combine: Expr → Expr → Expr) (read rest: List (Located Token))
    (isOperator: ∀ (item: Located Token) => item.value = Key symbol
      → Parse.operatorFrom item 0 levels = Some (level, LeftAssociative, combine))
    (known: level < 5)
    (written: Written read (l.tokensIn True ++ [Key symbol, ..r.tokensIn True]))
    (nested: NestedRuns self read.length)
    (ends: Parse.operatorAhead levels 0 rest = False):
    Parse.Runs (() => Parse.operators "an operator" levels (() => operand self)) read rest (combine l r) :=
  let (readL, more, split, isL, moreIs) := mapSplit .value read _ _ written
  match more with
    | [item, ..readR] =>
      let isItem: item.value = Key symbol := cases
      let isR: Written readR (r.tokensIn True) := cases
      let tree := Joined item level LeftAssociative combine (Operand readL l) (Operand readR r)
      rewrite split then
        Parse.runsOperators "an operator" levels _ tree rest
          (isOperator item isItem, known, known, known, byComputing, byComputing)
          (Both
            (operandRuns self l readL _ isL
              (nestedLess self _ _ nested (rewrite split then arithmetic [List.lengthAppend readL [item, ..readR]])))
            (operandRuns self r readR rest isR
              (nestedLess self _ _ nested (rewrite split then arithmetic [List.lengthAppend readL [item, ..readR]]))))
          ends

def Op.level: Op → Nat
  | Below | AtMost | Same => 2
  | Plus | Minus => 3
  | Times | Over | Rest => 4

theorem operatorKnown ∀ (op: Op): op.level < 5 := match op with
  | Plus | Minus | Times | Over | Rest | Below | AtMost | Same => byDecision

theorem operatorOf ∀ (op: Op) (item: Located Token)
    (is: item.value = Key op.symbol):
    Parse.operatorFrom item 0 levels = Some (op.level, LeftAssociative, Bin op) :=
  match item with
    | { value, offset, length } =>
      rewrite (is: value = Key op.symbol) then
        match op with
          | Plus | Minus | Times | Over | Rest | Below | AtMost | Same => byComputing

theorem operatorsRun ∀ (self: () → {Parse (Located Token)} Expr) (read rest: List (Located Token)) (e: Expr)
    (expected: Expected read rest e)
    (nested: NestedRuns self read.length):
    Parse.Runs (() => Parse.operators "an operator" levels (() => operand self)) read rest e :=
  let (written, ends) := expected
  match e with
    | Lit _ | Var _ => operatorsOfOne self _ read rest (operandRuns self _ read rest written nested) ends
    | Bin op l r =>
      operatorsOfTwo self l r op.symbol op.level
        (Bin op)
        read
        rest
        (operatorOf op)
        (operatorKnown op)
        written
        nested
        ends
    | Not inner =>
      match read with
        | [word, ..others] =>
          let isNot: word.value = Key "not" := cases
          let isInner: Written others (inner.tokensIn True) := cases
          let run: Parse.Runs (() => negation self) [word, ..others] rest (Not inner) :=
            Parse.runsOnThen
              (keyRuns "not" word _ isNot)
              (Parse.runsOnMap Not (atomRuns self inner others rest isInner (nestedLess self _ _ nested arithmetic)))
          operatorsOfOne self _ _ rest
            (Parse.runsOneOfNext
              (() => atom self)
              (() => negation self)
              []
              [word, ..others]
              rest
              (Not inner)
              (atomDeclines self "not" word (others ++ rest) isNot byComputing byComputing byComputing)
              (Parse.runsOneOfFirst (() => negation self) [] [word, ..others] rest (Not inner) run))
            ends
    | AndAlso l r =>
      operatorsOfTwo self l r "and" 1 AndAlso read rest
        (item is => match item with | { value, .. } => rewrite (is: value = Key "and"))
        byDecision
        written
        nested
        ends
    | OrElse l r =>
      operatorsOfTwo self l r "or" 0 OrElse read rest
        (item is => match item with | { value, .. } => rewrite (is: value = Key "or"))
        byDecision
        written
        nested
        ends

theorem wrapPlain ∀ (inner: Bool) (tokens: List Token)
    (plain: List.All Plain tokens):
    List.All Plain (wrap inner tokens) :=
  match inner with
    | True => (byComputing, List.allAppend Plain tokens [Key ")"] plain (byComputing, byComputing))
    | False => plain

theorem bothPlain ∀ (l r: List Token) (between: Token)
    (plainL: List.All Plain l)
    (is: Plain between)
    (plainR: List.All Plain r):
    List.All Plain (l ++ [between, ..r]) :=
  List.allAppend Plain l [between, ..r] plainL (is, plainR)

theorem tokensPlain ∀ (e: Expr) (inner: Bool) (named: e.named = True): List.All Plain (e.tokensIn inner) := match e with
  | Lit (Truth True) | Lit (Truth False) => (byComputing, byComputing)
  | Lit (Number n) => cases
  | Var name => (named, byComputing)
  | Bin op l r =>
    wrapPlain inner _
      (bothPlain
        (l.tokensIn True)
        (r.tokensIn True)
        (Key op.symbol)
        (tokensPlain l True cases)
        (match op with | Plus | Minus | Times | Over | Rest | Below | AtMost | Same => byComputing)
        (tokensPlain r True cases))
  | Not e => wrapPlain inner _ (byComputing, tokensPlain e True named)
  | AndAlso l r =>
    wrapPlain inner _ (bothPlain _ _ (Key "and") (tokensPlain l True cases) byComputing (tokensPlain r True cases))
  | OrElse l r =>
    wrapPlain inner _ (bothPlain _ _ (Key "or") (tokensPlain l True cases) byComputing (tokensPlain r True cases))

--| The lexer gives the printed tokens back (`scanRuns`), and `expression`
--| reads them as the expression they print.
theorem printedExpressionIsReadBack: PrintedExpressionIsReadBack := expr named =>
  let steps := spacedSteps expr.tokens
  let plain := tokensPlain expr False named
  let lexes := spacedLexes expr.tokens plain
  let tokens := lexedAt 0 steps
  let written: tokens.map .value = expr.tokens := rewrite lexedValues steps 0, stepsValues expr.tokens
  let runs: Parse.Runs expression tokens [] expr :=
    Parse.runsRecursive _ Expected
      (self read rest e good nested => operatorsRun self read rest e good nested)
      tokens
      []
      expr
      (Both written byComputing)
  Parse.runsTokens expr.text scan expression tokens expr
    (Parse.runsFromAll expr.text scan expr.text.toList [] tokens
      (rewrite List.appendNil expr.text.toList)
      byComputing
      (scanRuns
        (Parse.State.start expr.text.toList)
        expr.text.toList
        steps
        (blanksEnd expr.text.toList (textClear expr.tokens plain))
        lexes))
    runs
