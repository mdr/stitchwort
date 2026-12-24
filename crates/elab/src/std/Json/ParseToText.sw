-- The text round trip: `Json.parse` reads back what `Json.toText` writes
-- (`Json.parseToText`), for a value whose objects each have different keys
-- and which nests no deeper than the reader allows. Here: the two
-- conditions, and strings.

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

--| [`Json.Reader.stringEscaped`] for a character taken apart.
--|
--| A code up to 92 is each computed: the quotation mark (34) and the
--| backslash (92), the five short escapes and the other control characters,
--| whose `\u00XX` the reader turns back into the character. A code above 92
--| is written as it is and read as it is, whatever it is.
theorem Json.Reader.stringEscapedCode ∀ (code: Nat)
    (valid: Char.isScalar code = True) (read tail: List Char):
    Json.Reader.string read (Json.escapeOnto (MkChar code valid) tail)
      = Json.Reader.string [MkChar code valid, ..read] tail :=
  match code with
    | 0 |
        1 |
        2 |
        3 |
        4 |
        5 |
        6 |
        7 |
        8 |
        9 |
        10 |
        11 |
        12 |
        13 |
        14 |
        15 |
        16 |
        17 |
        18 |
        19 |
        20 |
        21 |
        22 |
        23 |
        24 |
        25 |
        26 |
        27 |
        28 |
        29 |
        30 |
        31 |
        32 |
        33 |
        34 |
        35 |
        36 |
        37 |
        38 |
        39 |
        40 |
        41 |
        42 |
        43 |
        44 |
        45 |
        46 |
        47 |
        48 |
        49 |
        50 |
        51 |
        52 |
        53 |
        54 |
        55 |
        56 |
        57 |
        58 |
        59 |
        60 |
        61 |
        62 |
        63 |
        64 |
        65 |
        66 |
        67 |
        68 |
        69 |
        70 |
        71 |
        72 |
        73 |
        74 |
        75 |
        76 |
        77 |
        78 |
        79 |
        80 |
        81 |
        82 |
        83 |
        84 |
        85 |
        86 |
        87 |
        88 |
        89 |
        90 |
        91 |
        92 => Eq.cong (c => Json.Reader.string [c, ..read] tail) (Char.ext _ _ byComputing)
    | Succ
        (Succ
          (Succ
            (Succ
              (Succ
                (Succ
                  (Succ
                    (Succ
                      (Succ
                        (Succ
                          (Succ
                            (Succ
                              (Succ
                                (Succ
                                  (Succ
                                    (Succ
                                      (Succ
                                        (Succ
                                          (Succ
                                            (Succ
                                              (Succ
                                                (Succ
                                                  (Succ
                                                    (Succ
                                                      (Succ
                                                        (Succ
                                                          (Succ
                                                            (Succ
                                                              (Succ
                                                                (Succ
                                                                  (Succ
                                                                    (Succ
                                                                      (Succ
                                                                        (Succ
                                                                          (Succ
                                                                            (Succ
                                                                              (Succ
                                                                                (Succ
                                                                                  (Succ
                                                                                    (Succ
                                                                                      (Succ
                                                                                        (Succ
                                                                                          (Succ
                                                                                            (Succ
                                                                                              (Succ
                                                                                                (Succ
                                                                                                  (Succ
                                                                                                    (Succ
                                                                                                      (Succ
                                                                                                        (Succ
                                                                                                          (Succ
                                                                                                            (Succ
                                                                                                              (Succ
                                                                                                                (Succ
                                                                                                                  (Succ
                                                                                                                    (Succ
                                                                                                                      (Succ
                                                                                                                        (Succ
                                                                                                                          (Succ
                                                                                                                            (Succ
                                                                                                                              (Succ
                                                                                                                                (Succ
                                                                                                                                  (Succ
                                                                                                                                    (Succ
                                                                                                                                      (Succ
                                                                                                                                        (Succ
                                                                                                                                          (Succ
                                                                                                                                            (Succ
                                                                                                                                              (Succ
                                                                                                                                                (Succ
                                                                                                                                                  (Succ
                                                                                                                                                    (Succ
                                                                                                                                                      (Succ
                                                                                                                                                        (Succ
                                                                                                                                                          (Succ
                                                                                                                                                            (Succ
                                                                                                                                                              (Succ
                                                                                                                                                                (Succ
                                                                                                                                                                  (Succ
                                                                                                                                                                    (Succ
                                                                                                                                                                      (Succ
                                                                                                                                                                        (Succ
                                                                                                                                                                          (Succ
                                                                                                                                                                            (Succ
                                                                                                                                                                              (Succ
                                                                                                                                                                                (Succ
                                                                                                                                                                                  (Succ
                                                                                                                                                                                    (Succ
                                                                                                                                                                                      (Succ
                                                                                                                                                                                        (Succ
                                                                                                                                                                                          (Succ
                                                                                                                                                                                            (Succ
                                                                                                                                                                                              (Succ
                                                                                                                                                                                                  more)))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))))) =>
      byComputing

--| The reader takes a character as written by [`Json.escapeOnto`], escaped
--| or not, for the character: reading it is reading what follows with the
--| character read.
theorem Json.Reader.stringEscaped ∀ (char: Char) (read tail: List Char):
    Json.Reader.string read (Json.escapeOnto char tail) = Json.Reader.string [char, ..read] tail :=
  match char with | MkChar code valid => Json.Reader.stringEscapedCode code valid read tail

--| The reader, after `read`, takes the characters written by
--| [`Json.quoteOnto`] up to the closing quote, and leaves what follows it.
theorem Json.Reader.stringQuoteOnto ∀ (chars read rest: List Char):
    Json.Reader.string read (Json.quoteOnto rest chars) = Ok (Text.fromList (read.reverse ++ chars), rest) :=
  match chars with
    | [] => rewrite List.appendNil read.reverse
    | [char, ..more] =>
      rewrite Json.Reader.stringEscaped char read (Json.quoteOnto rest more),
          Json.Reader.stringQuoteOnto more [char, ..read] rest,
          List.reverseCons char read,
          List.appendAssoc read.reverse [char] more

--| A string is read back from its text: after the opening quote, the reader
--| takes what [`Json.quoteOnto`] wrote for a text as that text, and leaves
--| what follows the closing quote. Every character: the escapes, a control
--| character's `\u00XX`, and a character outside the Basic Multilingual
--| Plane, which is written as itself and not as a surrogate pair.
theorem Json.Reader.stringQuoted ∀ (text: Text) (rest: List Char):
    Json.Reader.string [] (Json.quoteOnto rest text.toList) = Ok (text, rest) :=
  match text with | MkText chars => Json.Reader.stringQuoteOnto chars [] rest
