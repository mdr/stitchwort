-- The text round trip: `Json.parse` reads back what `Json.toText` writes
-- (`Json.parseToText`), for a value whose objects each have different keys
-- and which nests no deeper than the reader allows. Strings are in
-- `Json/ReadString.sw` and numbers in `Json/ReadNumber.sw`.

--| How deeply the value's arrays and objects nest: 0 for a value that is
--| neither, 1 for `[]` and `{}`, 2 for `[[1]]`. [`Json.parse`] reads a text
--| whose value is at most [`Json.maxDepth`] deep.
def Json.depth: (json: Json) → Nat
  | JList items => 1 + Json.depthOfItems items
  | JObject fields => 1 + Json.depthOfFields fields
  | _ => 0

--| The depth of the deepest of an array's items.
def Json.depthOfItems: (items: List Json) → Nat
  | [] => 0
  | [item, ..rest] => Nat.max (Json.depth item) (Json.depthOfItems rest)

--| The depth of the deepest of an object's values.
def Json.depthOfFields: (fields: List (Text, Json)) → Nat
  | [] => 0
  | [(_, value), ..rest] => Nat.max (Json.depth value) (Json.depthOfFields rest)

--| Whether every object in the value, at any depth, has a key at most once.
--| [`Json.parse`] refuses a text in which an object has a key twice, so only
--| such a value's text is read back.
def Json.keysApart: (json: Json) → Bool
  | JList items => Json.itemsKeysApart items
  | JObject fields => (fields.map (.fst)).isDistinct && Json.fieldsKeysApart fields
  | _ => True

--| [`Json.keysApart`] of each of an array's items.
def Json.itemsKeysApart: (items: List Json) → Bool
  | [] => True
  | [item, ..rest] => Json.keysApart item && Json.itemsKeysApart rest

--| [`Json.keysApart`] of each of an object's values.
def Json.fieldsKeysApart: (fields: List (Text, Json)) → Bool
  | [] => True
  | [(_, value), ..rest] => Json.keysApart value && Json.fieldsKeysApart rest

--| Whether the text starts as a value does: with a letter of `null`, `true`
--| or `false`, a quote, an opening bracket or brace, a minus or a digit.
def Json.Reader.starts: (chars: List Char) → Bool := matches
  | ['n', .._]
  | ['t', .._]
  | ['f', .._]
  | ['"', .._]
  | ['[', .._]
  | ['{', .._]
  | ['-', .._]
  | ['0', .._]
  | ['1', .._]
  | ['2', .._]
  | ['3', .._]
  | ['4', .._]
  | ['5', .._]
  | ['6', .._]
  | ['7', .._]
  | ['8', .._]
  | ['9', .._]

--| Digits written out start as a value does.
theorem Json.Reader.startsDigits ∀ (ds: List Nat)
    (all: Nat.Digits ds)
    (some: 1 ≤ ds.length) (tail: List Char):
    Json.Reader.starts (ds.map Nat.digitChar ++ tail) = True :=
  match ds, all with
    | [d, ..more], Both small others =>
      match d with
        | 0 | 1 | 2 | 3 | 4 | 5 | 6 | 7 | 8 | 9 => byComputing
        | Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ (Succ d))))))))) => cases

--| Every value's text starts as a value does.
theorem Json.Reader.startsWritten ∀ (json: Json) (rest: List Char):
    Json.Reader.starts (Json.writeOnto rest json) = True :=
  match json with
    | JNull | JBool True | JBool False | JText _ | JList [] | JList [_, .._] | JObject [] | JObject [(_, _), .._] =>
      byComputing
    | JNumber { digits, exponent } =>
      rewrite Json.Number.toTextChars { digits, exponent },
          List.appendAssoc digits.toText.toList (Json.Number.exponentChars exponent) rest then
        match digits with
          | NegSucc n => byComputing
          | OfNat n =>
            Nat.toTextAs n
              (chars value => Json.Reader.starts (chars ++ (Json.Number.exponentChars exponent ++ rest)) = True)
              (ds all canonical some =>
                Json.Reader.startsDigits ds all some (Json.Number.exponentChars exponent ++ rest))

--| No whitespace is skipped where a value starts.
theorem Json.Reader.spaceStarts ∀ (chars: List Char) (starts: Json.Reader.starts chars):
    Json.Reader.space chars = chars :=
  match chars with
    | ['n', .._] |
        ['t', .._] |
        ['f', .._] |
        ['"', .._] |
        ['[', .._] |
        ['{', .._] |
        ['-', .._] |
        ['0', .._] |
        ['1', .._] |
        ['2', .._] |
        ['3', .._] |
        ['4', .._] |
        ['5', .._] |
        ['6', .._] |
        ['7', .._] |
        ['8', .._] |
        ['9', .._] => byComputing

--| After an opening bracket, where a value starts, the reader reads items:
--| the array is not empty.
theorem Json.Reader.valueItems ∀ (fuel depth: Nat) (chars: List Char) (starts: Json.Reader.starts chars):
    Json.Reader.value (Succ fuel) (Succ depth) ['[', ..chars] = Json.Reader.items fuel depth [] chars :=
  match chars with
    | ['n', .._] |
        ['t', .._] |
        ['f', .._] |
        ['"', .._] |
        ['[', .._] |
        ['{', .._] |
        ['-', .._] |
        ['0', .._] |
        ['1', .._] |
        ['2', .._] |
        ['3', .._] |
        ['4', .._] |
        ['5', .._] |
        ['6', .._] |
        ['7', .._] |
        ['8', .._] |
        ['9', .._] => byComputing

--| Writing a character in front of a text makes it no shorter.
theorem Json.escapeOntoLength ∀ (char: Char) (rest: List Char): rest.length ≤ (Json.escapeOnto char rest).length :=
  match char.toNat with
    | 34 | 92 | 8 | 9 | 10 | 12 | 13 => arithmetic
    | code =>
      match control: code < 32 with
        | True => arithmetic
        | False => arithmetic

--| Writing a string in front of a text makes it no shorter.
theorem Json.quoteOntoLength ∀ (chars rest: List Char): rest.length ≤ (Json.quoteOnto rest chars).length :=
  match chars with
    | [] => arithmetic
    | [char, ..more] =>
      arithmetic [Json.quoteOntoLength more rest, Json.escapeOntoLength char (Json.quoteOnto rest more)]

--| Writing a value in front of a text makes it no shorter.
theorem Json.writeOntoLength ∀ (json: Json) (rest: List Char): rest.length ≤ (Json.writeOnto rest json).length :=
  match json with
    | JNull | JBool True | JBool False | JList [] | JObject [] => arithmetic
    | JNumber number => arithmetic [List.lengthAppend number.toText.toList rest]
    | JText text => arithmetic [Json.quoteOntoLength text.toList rest]
    | JList [item, ..items] =>
      arithmetic [Json.writeOntoLength item (Json.writeItemsOnto rest items), Json.writeItemsOntoLength items rest]
    | JObject [(key, value), ..fields] =>
      let after := Json.writeOnto (Json.writeFieldsOnto rest fields) value
      arithmetic [
        Json.quoteOntoLength key.toList [':', ..after],
        Json.writeOntoLength value (Json.writeFieldsOnto rest fields),
        Json.writeFieldsOntoLength fields rest
      ]

--| [`Json.writeOntoLength`] for the rest of an array.
theorem Json.writeItemsOntoLength ∀ (items: List Json) (rest: List Char):
    rest.length ≤ (Json.writeItemsOnto rest items).length :=
  match items with
    | [] => arithmetic
    | [item, ..more] =>
      arithmetic [Json.writeOntoLength item (Json.writeItemsOnto rest more), Json.writeItemsOntoLength more rest]

--| [`Json.writeOntoLength`] for the rest of an object.
theorem Json.writeFieldsOntoLength ∀ (fields: List (Text, Json)) (rest: List Char):
    rest.length ≤ (Json.writeFieldsOnto rest fields).length :=
  match fields with
    | [] => arithmetic
    | [(key, value), ..more] =>
      let after := Json.writeOnto (Json.writeFieldsOnto rest more) value
      arithmetic [
        Json.quoteOntoLength key.toList [':', ..after],
        Json.writeOntoLength value (Json.writeFieldsOnto rest more),
        Json.writeFieldsOntoLength more rest
      ]

--| A string is read back from its text as a value.
theorem Json.Reader.valueString ∀ (text: Text) (fuel depth: Nat) (rest: List Char):
    Json.Reader.value (Succ fuel) depth ['"', ..Json.quoteOnto rest text.toList] = Ok (JText text, rest) :=
  rewrite Json.Reader.stringQuoted text rest

--| Keys that are different, and none of them in `seen`: the first is not in
--| `seen`, and the others are different and not in it with the first.
theorem Json.Reader.distinctNext ∀ (seen: Set Text) (key: Text)
    (keys: List Text) (distinct: List.isDistinctFrom seen [key, ..keys]):
    seen.contains key = False ∧ List.isDistinctFrom (seen.insert key) keys = True :=
  rewrite Set.insertNewEq seen key at distinct then
    match held: seen.contains key with | False => (byComputing, distinct)

--| A value is read back from its text, up to what closes it, whatever
--| follows that: the reader takes what [`Json.writeOnto`] wrote as the
--| same value, if its objects have different keys and it nests no deeper
--| than `depth`.
--|
--| `enough` gives the reader steps for the whole text twice over, which is
--| what [`Json.parseWithin`] starts it with. By induction on the value, with
--| [`Json.Reader.itemsWritten`] and [`Json.Reader.membersWritten`] proved
--| along with it.
theorem Json.Reader.valueWritten ∀ (json: Json) (fuel depth: Nat) (rest: List Char)
    (ends: Json.Reader.ends rest) (apart: Json.keysApart json)
    (shallow: Json.depth json ≤ depth)
    (enough: 2 * (Json.writeOnto rest json).length < fuel):
    Json.Reader.value fuel depth (Json.writeOnto rest json) = Ok (json, rest) :=
  match fuel with
    | Succ fuel =>
      match json with
        | JNull | JBool True | JBool False => byComputing
        | JNumber number => Json.Reader.valueNumber number fuel depth rest ends
        | JText text => Json.Reader.valueString text fuel depth rest
        | JList [] | JObject [] =>
          match depth with
            | Succ depth => byComputing
        | JList [item, ..items] =>
          match depth with
            | Succ depth =>
              rewrite Json.Reader.valueItems fuel depth
                    (Json.writeOnto (Json.writeItemsOnto rest items) item)
                    (Json.Reader.startsWritten item (Json.writeItemsOnto rest items)) then
                Json.Reader.itemsWritten item items fuel depth [] rest apart shallow arithmetic
        | JObject [(key, value), ..fields] =>
          match depth with
            | Succ depth =>
              Json.Reader.membersWritten key value fields fuel depth Set.empty [] rest apart.left apart.right shallow
                  arithmetic

--| An array's items are read back from their text, from any of them on:
--| `read` holds those before, last first.
theorem Json.Reader.itemsWritten ∀ (item: Json) (items: List Json) (fuel depth: Nat) (read: List Json)
    (rest: List Char) (apart: Json.itemsKeysApart [item, ..items])
    (shallow: Json.depthOfItems [item, ..items] ≤ depth)
    (enough: 2 * (Json.writeOnto (Json.writeItemsOnto rest items) item).length + 1 < fuel):
    Json.Reader.items fuel depth read (Json.writeOnto (Json.writeItemsOnto rest items) item)
      = Ok (JList (read.reverse ++ [item, ..items]), rest) :=
  match fuel with
    | Succ fuel =>
      match items with
        | [] =>
          rewrite Json.Reader.valueWritten item fuel depth
                [']', ..rest]
                byComputing
                apart.left
                (Nat.leTrans _ _ _ (Nat.leMaxLeft _ _) shallow)
                arithmetic,
              List.reverseCons item read
        | [next, ..more] =>
          let after := Json.writeOnto (Json.writeItemsOnto rest more) next
          rewrite Json.Reader.valueWritten item fuel depth
                [',', ..after]
                byComputing
                apart.left
                (Nat.leTrans _ _ _ (Nat.leMaxLeft _ _) shallow)
                arithmetic,
              Json.Reader.spaceStarts after (Json.Reader.startsWritten next (Json.writeItemsOnto rest more)),
              Json.Reader.itemsWritten next more fuel depth
                [item, ..read]
                rest
                apart.right
                (Nat.leTrans _ _ _ (Nat.leMaxRight _ _) shallow)
                (arithmetic [Json.writeOntoLength item [',', ..after]]),
              List.reverseCons item read,
              List.appendAssoc read.reverse [item] [next, ..more]

--| An object's entries are read back from their text, from any of them on:
--| `read` holds those before, last first, and `seen` their keys, which are
--| none of the keys to come.
theorem Json.Reader.membersWritten ∀ (key: Text) (value: Json) (fields: List (Text, Json)) (fuel depth: Nat)
    (seen: Set Text) (read: List (Text, Json)) (rest: List Char)
    (distinct: List.isDistinctFrom seen [key, ..fields.map (.fst)])
    (apart: Json.fieldsKeysApart [(key, value), ..fields])
    (shallow: Json.depthOfFields [(key, value), ..fields] ≤ depth)
    (enough: 2 * (Json.quoteOnto [':', ..Json.writeOnto (Json.writeFieldsOnto rest fields) value] key.toList).length + 1
      < fuel):
    Json.Reader.members fuel depth seen read [
      '"',
      ..Json.quoteOnto [':', ..Json.writeOnto (Json.writeFieldsOnto rest fields) value] key.toList
    ]
      = Ok (JObject (read.reverse ++ [(key, value), ..fields]), rest) :=
  match fuel with
    | Succ fuel =>
      let written := Json.writeOnto (Json.writeFieldsOnto rest fields) value
      let (fresh, others) := Json.Reader.distinctNext seen key (fields.map (.fst)) distinct
      let longer := Json.quoteOntoLength key.toList [':', ..written]
      let starts := Json.Reader.startsWritten value (Json.writeFieldsOnto rest fields)
      rewrite Json.Reader.stringQuoted key [':', ..written], fresh, Json.Reader.spaceStarts written starts then
        match fields with
          | [] =>
            rewrite Json.Reader.valueWritten value fuel depth
                  ['}', ..rest]
                  byComputing
                  apart.left
                  (Nat.leTrans _ _ _ (Nat.leMaxLeft _ _) shallow)
                  arithmetic,
                List.reverseCons (key, value) read
          | [(nextKey, nextValue), ..more] =>
            let after :=
              ['"', ..Json.quoteOnto [':', ..Json.writeOnto (Json.writeFieldsOnto rest more) nextValue] nextKey.toList]
            rewrite Json.Reader.valueWritten value fuel depth
                  [',', ..after]
                  byComputing
                  apart.left
                  (Nat.leTrans _ _ _ (Nat.leMaxLeft _ _) shallow)
                  arithmetic,
                Json.Reader.membersWritten nextKey nextValue more fuel depth
                  (seen.insert key)
                  [(key, value), ..read]
                  rest
                  others
                  apart.right
                  (Nat.leTrans _ _ _ (Nat.leMaxRight _ _) shallow)
                  (arithmetic [Json.writeOntoLength value [',', ..after]]),
                List.reverseCons (key, value) read,
                List.appendAssoc read.reverse [(key, value)] [(nextKey, nextValue), ..more]

--| [`Json.parseToText`] with a limit of your own on nesting.
theorem Json.parseWithinToText ∀ (maxDepth: Nat) (json: Json) (apart: Json.keysApart json)
    (shallow: Json.depth json ≤ maxDepth):
    Json.parseWithin maxDepth json.toText = Ok json :=
  let written := Json.writeOnto [] json
  rewrite Json.Reader.spaceStarts written (Json.Reader.startsWritten json []),
      Json.Reader.valueWritten json (2 * written.length + 2) maxDepth [] byComputing apart shallow arithmetic

--| A value's text reads back as the value: [`Json.parse`] undoes
--| [`Json.toText`]. It asks two things of the value, and nothing of its
--| strings or its numbers: every object in it has each key at most once
--| ([`Json.keysApart`]), and its arrays and objects nest at most
--| [`Json.maxDepth`] deep. Both are needed, since the reader refuses a text
--| that breaks either: `{"a":null,"a":null}`, or 129 arrays inside one
--| another.
theorem Json.parseToText ∀ (json: Json) (apart: Json.keysApart json)
    (shallow: Json.depth json ≤ Json.maxDepth):
    Json.parse json.toText = Ok json :=
  Json.parseWithinToText Json.maxDepth json apart shallow
