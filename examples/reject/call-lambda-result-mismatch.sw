-- expect-error: E-TYPE-MISMATCH
-- The type of a call is what its lambda gives: the lambda's result is what
-- doesn't fit, not the whole call, also where the call is piped on or a dot
-- call's receiver (SW-8066).
import Std (List, Nat, Text)

type Builder (a: Type) = { run: Nat → a, notes: List Text }

def Builder.of (run: Nat → a): Builder a := { run, notes = [] }
def Builder.with (b: Builder a) (note: Text): Builder a := { b | notes = [note, ..b.notes] }

def alone: Builder Text := Builder.of (n => n)
def piped: Builder Text := Builder.of (n => Nat.max n 3) |> .with "x"
def dotted: Builder Text := (Builder.of (n => Nat.max n 3)).with "x"
def bare: List Text := [1, 2].map (n => Nat.max n 3) |> .reverse

-- No lambda says the type: the whole call is told.
def twice (n: Nat): Nat := 2 * n
def named: Builder Text := Builder.of twice |> .with "x"
