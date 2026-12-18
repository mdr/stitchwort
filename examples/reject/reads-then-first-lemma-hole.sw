-- expect-error: E-UNSOLVED
-- Every step of a seven-step chain has its first lemma written `_`. No
-- later parameter of `Parse.readsThen` nor its result mentions that lemma,
-- so nothing can ever work it out: the error is at the first `_`, naming
-- `readsFirst`, without elaborating the body: the later error in it
-- (a `rewrite` whose rule's type isn't known) would cost every retry of
-- the six enclosing calls (SW-7224).
import Std (Char, Exists, Fail, List, Nat, Parse, Text)
import Std.Parse (char, nat, satisfy, takeWhile1, text)

type Entry = { low: Nat, high: Nat, letter: Char, password: Text }

def line(): {Parse Char} Entry :=
  let low := nat()
  char '-'
  let high := nat()
  char ' '
  let letter := satisfy "a lowercase letter" Char.isAsciiLowercase
  text ": "
  let password := takeWhile1 "a password" Char.isAsciiLowercase
  { low, high, letter, password }

def Digits (read: List Char) (n: Nat): Prop := read ≠ [] ∧ read.all Parse.isDigit = True ∧ n = Parse.digitsValue read

def Written (line: List Char) (entry: Entry): Prop :=
  ∃ (low: List Char) => ∃ (high: List Char) => line
    = low ++ ['-'] ++ high ++ [' ', entry.letter, ':', ' '] ++ entry.password.toList
    ∧ Digits low entry.low
    ∧ Digits high entry.high
    ∧ entry.letter.isAsciiLowercase = True
    ∧ entry.password.toList ≠ []
    ∧ entry.password.toList.all Char.isAsciiLowercase = True

theorem readsLine: Parse.Reads line Written := Parse.readsThen _ (lowRead low lowDigits =>
  Parse.readsThen _ (dashRead u1 dash =>
    Parse.readsThen _ (highRead high highDigits =>
      Parse.readsThen _ (spaceRead u2 space =>
        Parse.readsThen _ (letterRead letter (Both letterIs lower) =>
          Parse.readsThen _ (colonRead u3 colon =>
            Parse.readsThen _ (passwordRead password (Both nonEmpty (Both lowers made)) =>
              Parse.readsDone
                { low, high, letter, password }
                (rewrite made then
                  Witness lowRead
                    (Witness highRead
                      (Both
                        (rewrite dash, space, letterIs, colon, List.appendNil passwordRead)
                        (Both lowDigits (Both highDigits (Both lower (Both nonEmpty lowers))))))))))))))
