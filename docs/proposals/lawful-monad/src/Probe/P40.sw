namespace Probe.P40

import Std (Eq, Quot)
import Probe.Monad (Monad)

--| A parser as a named record around a function: the shape an `instance`
--| head needs (a type name). Laws by funext under the record's field.
type Parser (a: Type) = { run: List Char → Option (a, List Char) }

def Parser.pure [a: Type] (x: a): Parser a := { run = input => Some (x, input) }

def Parser.flatMap [a b: Type] (p: Parser a) (k: a → Parser b): Parser b := {
  run = input =>
    match p.run input with
      | None => None
      | Some (x, rest) => (k x).run rest
}

theorem Parser.ext ∀ [a: Type] (p q: Parser a) (same: ∀ (input: List Char) => p.run input = q.run input): p = q :=
  Eq.cong (run => ({ run = run }: Parser a)) (Quot.funext (List Char) (input => Option (a, List Char)) p.run q.run same)

def parserMonad: Monad (a => Parser a) := {
  pure = Parser.pure,
  flatMap = Parser.flatMap,
  pureFlatMap = x k => byComputing,
  flatMapPure = [a: Type] (p: Parser a) =>
    Parser.ext (Parser.flatMap p (x => Parser.pure x)) p (input =>
      match p.run input with
        | None => byComputing
        | Some (x, rest) => byComputing),
  flatMapAssoc = [a b c: Type] (p: Parser a) (k: a → Parser b) (h: b → Parser c) =>
    Parser.ext (Parser.flatMap (Parser.flatMap p k) h) (Parser.flatMap p (x => Parser.flatMap (k x) h)) (input =>
      match p.run input with
        | None => byComputing
        | Some (x, rest) => byComputing)
}
