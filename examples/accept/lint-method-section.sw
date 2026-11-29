-- expect-warning: L-METHOD-SECTION
-- A lambda that only calls a dot chain on its parameter, `x => x.f.g args`,
-- is the method section `.f.g args`: the lint `method-section` (a hint) says
-- so, and its fix writes it. A section that is an argument takes no
-- arguments, so one with arguments or an operator keeps its brackets, and
-- one without drops them.
import Std (List, Nat, Text, Bool)

type Person = { name: Text, age: Nat }

def names (people: List Person): List Text := people.map (p => p.name)

def lengths (people: List Person): List Nat := people.map (p => p.name.length)

def starts (lines: List Text): List Bool := lines.map (l => l.startsWith "a")

def adults (people: List Person): List Person := people.filter (p => p.age < 18)

def named (people: List Person) (wanted: Text): List Person := people.filter (p => p.name == wanted)

def older (people: List Person): List Nat := people.map (p => p.age + 1)

def pairs (xs: List (Nat, Nat)): List Nat := xs.map (e => e.fst)

def shadowed (p: Person) (people: List Person): List Text := people.map (p => p.name)
