-- `Parse.one` and `Parse.fail`, `Parse.expected`: a walk over a parser that
-- reads an item and then fails. `Parse.readsOne`, `Parse.readsFail` and
-- `Parse.readsExpected` are registered `@[walk]`, so `byWalking []` needs
-- no lemma in its brackets, and a `Parse.fail` leaf is closed by its
-- lemma instead of left with an unsolved spec.

import Std (Parse, Option, Nat)

def pickOrFail(): {Parse Nat} Nat :=
  let item := Parse.one "a number" (n => Some n)
  Parse.fail "not allowed"

theorem readsPickOrFail: Parse.Reads (() => pickOrFail()) (read value => False) := byWalking []

def pickOrExpect(): {Parse Nat} Nat :=
  let item := Parse.one "a number" (n => Some n)
  Parse.expected "nothing more"

theorem readsPickOrExpect: Parse.Reads (() => pickOrExpect()) (read value => False) := byWalking []
