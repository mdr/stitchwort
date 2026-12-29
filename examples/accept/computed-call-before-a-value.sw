-- A call whose function is worked out by an expression, `(if quiet then askTwice else askOnce) ()`, beside a value that says the place needs a number: another item of the list, another argument of the same type, the other branch of an `if`. The call runs where it is written, whichever of the two comes first. Where a computation is what the program says goes there (`kept`), and where nothing beside the call says anything (`alone`), it stays a computation, and nothing runs. `asks` counts the questions a function asks: each theorem shows the count beside the function.
import Std (Bool, Effect, List, Nat, Option)

ability Ask where
  ask: () → {Ask} Nat

def askOnce(): {Ask} Nat := ask()

def askTwice(): {Ask} Nat := ask() + ask()

def both (left right: a): List a := [left, right]

def ignore (value: a): Nat := 1

-- How often `program` asks; each question is answered with 3.
def asks (program: () → {Ask} a): Nat :=
  handle program() with
    | return _ => 0
    | ask(), resume => resume 3 + 1

def callFirst (quiet: Bool) (n: Nat): {Ask} Nat := [(if quiet then askTwice else askOnce) (), n].length

theorem callFirstAsks: asks (() => callFirst True 4) = 2 := byComputing

def valueFirst (quiet: Bool) (n: Nat): {Ask} Nat := [n, (if quiet then askTwice else askOnce) ()].length

theorem valueFirstAsks: asks (() => valueFirst True 4) = 2 := byComputing

def numberLast (quiet: Bool): {Ask} Nat := [(if quiet then askTwice else askOnce) (), 7].length

theorem numberLastAsks: asks (() => numberLast True) = 2 := byComputing

def severalCalls (quiet: Bool) (n: Nat): {Ask} Nat :=
  [(if quiet then askTwice else askOnce) (), (if quiet then askOnce else askTwice) (), n].length

theorem severalCallsAsk: asks (() => severalCalls True 4) = 3 := byComputing

def nested (quiet: Bool) (n: Nat): {Ask} Nat := [[(if quiet then askTwice else askOnce) ()], [n]].length

theorem nestedAsks: asks (() => nested True 4) = 2 := byComputing

def inPairs (quiet: Bool) (n: Nat): {Ask} Nat := [((if quiet then askTwice else askOnce) (), 1), (n, 1)].length

theorem inPairsAsks: asks (() => inPairs True 4) = 2 := byComputing

def inConstructors (quiet: Bool) (n: Nat): {Ask} Nat := [Some ((if quiet then askTwice else askOnce) ()), Some n].length

theorem inConstructorsAsks: asks (() => inConstructors True 4) = 2 := byComputing

def arguments (quiet: Bool) (n: Nat): {Ask} Nat := (both ((if quiet then askTwice else askOnce) ()) n).length

theorem argumentsAsk: asks (() => arguments True 4) = 2 := byComputing

def namedArguments (quiet: Bool) (n: Nat): {Ask} Nat :=
  (both (right := n) (left := (if quiet then askTwice else askOnce) ())).length

theorem namedArgumentsAsk: asks (() => namedArguments True 4) = 2 := byComputing

def branch (quiet asked: Bool) (n: Nat): {Ask} Nat :=
  ignore (if asked then (if quiet then askTwice else askOnce) () else n)

theorem branchAsks: asks (() => branch True True 4) = 2 := byComputing

def arm (quiet: Bool) (n: Nat): {Ask} Nat :=
  ignore
    (match n with
      | 0 => (if quiet then askTwice else askOnce) ()
      | more => more)

theorem armAsks: asks (() => arm True 0) = 2 := byComputing

theorem otherBranchAsks: asks (() => branch True False 4) = 0 := byComputing

-- The call in a list at the end of a branch, and given back by `same`, which
-- takes a value of any type.
def same (value: a): a := value

def listBranch (quiet asked: Bool) (n: Nat): {Ask} Nat :=
  (if asked then [(if quiet then askTwice else askOnce) ()] else [n]).length

theorem listBranchAsks: asks (() => listBranch True True 4) = 2 := byComputing

def listBranchLast (quiet asked: Bool) (n: Nat): {Ask} Nat :=
  (if asked then [n] else [(if quiet then askTwice else askOnce) ()]).length

theorem listBranchLastAsks: asks (() => listBranchLast True False 4) = 2 := byComputing

def listArm (quiet: Bool) (n: Nat): {Ask} Nat :=
  ignore
    (match n with
      | 0 => [(if quiet then askTwice else askOnce) ()]
      | more => [more])

theorem listArmAsks: asks (() => listArm True 0) = 2 := byComputing

def givenBack (quiet: Bool) (n: Nat): {Ask} Nat := [same ((if quiet then askTwice else askOnce) ()), n].length

theorem givenBackAsks: asks (() => givenBack True 4) = 2 := byComputing

def givenBackLast (quiet: Bool) (n: Nat): {Ask} Nat := [n, same ((if quiet then askTwice else askOnce) ())].length

theorem givenBackLastAsks: asks (() => givenBackLast True 4) = 2 := byComputing

def alone (quiet: Bool): {Ask} Nat := [(if quiet then askTwice else askOnce) ()].length

theorem aloneAsks: asks (() => alone True) = 0 := byComputing

def Thunk: Type := Effect.Comp Effect.NoOp Effect.NoRes Nat

def one (n: Nat): Thunk := n

def two (n: Nat): Thunk := n + 1

def kept (quiet: Bool): Nat :=
  let many: List Thunk := [(if quiet then one else two) 3, 4]
  many.length

def keptInBranch (quiet: Bool): Nat :=
  let many: List Thunk := if quiet then [(if quiet then one else two) 3] else [4]
  many.length
