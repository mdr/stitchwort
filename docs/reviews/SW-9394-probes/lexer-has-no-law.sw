-- What a proof about a parser built with `Parse.lexer` needs, and the library
-- doesn't have: the tokens it gives for a text read token by token. `Parse.many`'s
-- law (`Parse.runsMany`) doesn't do, since a token's value holds its offset.
import Std (Char, Exists, List, Parse, Text)

theorem lexes ∀ (blanks: () → {Parse Char} ()) (token: () → {Parse Char} a) (state: Parse.State Char)
    (word space rest: List Char) (value: a)
    (reads: Parse.Runs token word (space ++ rest) value)
    (before: Parse.Runs blanks [] (word ++ space) ())
    (after: Parse.Runs blanks space rest ()):
    ∃ (length offset: Nat) => Parse.RunsFrom state (() => Parse.lexer blanks token) (word ++ space) [] [
      { value, offset, length }
    ] :=
  ?
