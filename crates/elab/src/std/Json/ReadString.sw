-- Strings in the text round trip: `Json.Reader.string` reads back what
-- `Json.quoteOnto` writes, for every text.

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
