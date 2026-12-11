-- None of these is a method section: a parameter used again, a body that is
-- the parameter or a call of a function on it (`f x`, eta), a lambda with
-- several parameters, one with a written type, a body that does not start
-- with the dot chain, and a lambda with an `@[allow]`.
import Std (List, Nat, Text)

type Person = { name: Text, age: Nat }

def twice (people: List Person): List Nat := people.map (p => p.age + p.age)

def argument (xs: List Nat): List Nat := xs.map (x => x.max x)

def same (xs: List Nat): List Nat := xs.map (x => x)

def eta (people: List Person): List Text := people.map (p => Person.name p)

def plain (xs: List Nat): List Nat := xs.map (x => Nat.add x 1)

def folded (xs: List Nat): Nat := xs.foldLeft 0 (acc x => acc.add x)

def typed (people: List Person): List Text := people.map ((p: Person) => p.name)

def later (people: List Person): List Nat := people.map (p => 1 + p.age)

def turned (people: List Person): List Person := people.filter (p => 18 <= p.age)

def inside (people: List Person): List Person := people.filter (p => !(p.age == 3))

@[allow "method-section"]
def allowed (people: List Person): List Text := people.map (p => p.name)

def section (people: List Person): List Text := people.map .name

-- A comprehension lowers to a lambda over its generator's pattern: code the
-- reader didn't write as a lambda, so it is no method section even when the
-- item is a dot chain on the generator's variable.
def comprehension (people: List Person): List Text := [for p in people => p.name]

def comprehensionFilter (people: List Person): List Text := [for p in people, if 18 <= p.age => p.name]
