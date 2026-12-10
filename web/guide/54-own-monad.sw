-- A parser of your own, as a record around a function. Give it a `Monad`
-- instance, proving the three monad laws, and `let x <- p` reads its steps
-- as it reads an `Option`'s: each step runs on what the last one left.
import Std (Functor, Monad, Eq, Quot, List, Option)

type Parser (a: Type) = { run: List Char → Option (a, List Char) }

def Parser.pure (x: a): Parser a := { run = input => Some (x, input) }

def Parser.flatMap (p: Parser a) (k: a → Parser b): Parser b := {
  run = input =>
    match p.run input with
      | None => None
      | Some (x, rest) => (k x).run rest
}

def digit: Parser Nat := {
  run = match
    | [c, ..rest] => c.digitValue.map (d => (d, rest))
    | [] => None
}

-- Two digits, read as a number.
def twoDigits: Parser Nat :=
  let tens <- digit
  let ones <- digit
  Parser.pure (tens * 10 + ones)

test "two digits" := twoDigits.run "42!".toList == Some (42, ['!'])
test "not two digits" := twoDigits.run "4x".toList == None

-- Two parsers are equal when they give the same result on every input.
theorem Parser.ext ∀ [a: Type] (p q: Parser a) (same: ∀ (input: List Char) => p.run input = q.run input): p = q :=
  Eq.cong (run => ({ run = run }: Parser a)) (Quot.funext (List Char) (input => Option (a, List Char)) p.run q.run same)

-- The laws, proved once, by cases on what the first step gives.
instance Parser.instFunctor: Functor Parser := {
  map = p g => Parser.flatMap p (x => Parser.pure (g x)),
  mapId = p => Parser.ext _ p (input => match p.run input with | None | Some _ => byComputing),
  mapMap = p g h => Parser.ext _ _ (input => match p.run input with | None | Some _ => byComputing)
}

instance Parser.instMonad: Monad Parser :=
  Monad.fromFlatMap Parser.pure Parser.flatMap
    (x k => byComputing)
    ([a: Type] (p: Parser a) => Parser.ext _ p (input => match p.run input with | None | Some _ => byComputing))
    ([a b c: Type] (p: Parser a) (k: a → Parser b) (h: b → Parser c) =>
      Parser.ext _ _ (input => match p.run input with | None | Some _ => byComputing))
