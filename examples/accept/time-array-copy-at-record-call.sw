-- expect-warning: W-ARRAY-COPY
-- An array used again after being passed inside a record built at the call
-- (a tuple, or a record type) to a definition that changes that field: the
-- copy is charged at the call, and the time function names the field's
-- type from the argument written there.
import Std (Array, List, Nat)

def hundred: Array Nat := Array.replicate (count := 100) 0

type Two = { one: Array Nat, two: Array Nat }

def changeOne (p: Two): Array Nat := p.one.set 0 9

def viaRecord (x y: Array Nat): Nat := (changeOne { one = x, two = y }).size + x.size

theorem viaRecordCopies: viaRecord.time hundred hundred = 108 := byComputing

def tally (xs: List (Nat, Nat)) (start: (Array Nat, Nat)): (Array Nat, Nat) :=
  xs.foldLeft start ((acc, count) x => (acc.set x.fst x.snd, count + 1))

def viaTuple (a: Array Nat): Nat := (tally [(0, 1)] (a, 0)).fst.size + a.size

theorem viaTupleCopies: viaTuple.time hundred = 115 := byComputing
