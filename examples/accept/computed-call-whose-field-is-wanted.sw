-- A call whose function is worked out by an expression, `(if quiet then askTwice else askOnce) ()`, as an argument whose parameter takes any type, where the function beside it wants a field of the value: `into E (n => n.max 1)`. That function is a plain one, which can't run a computation, so the call runs before `into` is called, as the same call by name does (SW-8779). Where the function may perform (`intoAny`), or no field is wanted, the call stays a computation; `intoAny`'s function then runs it for each field. `asks` counts the questions a function asks: each theorem shows the count beside the function.
import Std (Nat)

ability Ask where
  ask: () → {Ask} Nat

def askOnce(): {Ask} Nat := ask()

def askTwice(): {Ask} Nat := ask() + ask()

def into (x: a) (f: a → b): b := f x

def intoAny (x: a) (f: a → {e} b): {e} b := f x

-- How often `program` asks; each question is answered with 3.
def asks (program: () → {Ask} a): Nat :=
  handle program() with
    | return _ => 0
    | ask(), resume => resume 3 + 1

def byName(): {Ask} Nat := into (askTwice()) (n => n.max 1)

theorem byNameAsks: asks (() => byName()) = 2 := byComputing

def computed (quiet: Bool): {Ask} Nat := into ((if quiet then askTwice else askOnce) ()) (n => n.max 1)

theorem computedAsks: asks (() => computed True) = 2 := byComputing

def twoFields (quiet: Bool): {Ask} Nat := into ((if quiet then askTwice else askOnce) ()) (n => n.max 1 + n.min 2)

theorem twoFieldsAsks: asks (() => twoFields True) = 2 := byComputing

def section (quiet: Bool): {Ask} Nat := into ((if quiet then askTwice else askOnce) ()) (.max 1)

theorem sectionAsks: asks (() => section True) = 2 := byComputing

def noField (quiet: Bool): {Ask} Nat := into ((if quiet then askTwice else askOnce) ()) (_ => 1)

theorem noFieldAsks: asks (() => noField True) = 0 := byComputing

def twoRuns (quiet: Bool): {Ask} Nat := intoAny ((if quiet then askTwice else askOnce) ()) (n => n.max 1 + n.min 2)

theorem twoRunsAsks: asks (() => twoRuns True) = 4 := byComputing
