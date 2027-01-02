-- Handlers that go on twice, not at all or later: the same on every runner.
import Std (Abort, Array, Bytes, Each, Emit, Fail, IO, List, Map, Nat, Set, State, Text)

ability Flip where
  flip: Text → {Flip} Bool

def both (prog: () → {Flip | e} a): {e} List a :=
  handle prog() with
    | return x => [x]
    | flip _, resume => resume True ++ resume False

def backwards (prog: () → {Flip | e} a): {e} List a :=
  handle prog() with
    | return x => [x]
    | flip _, resume =>
      let later := resume False
      let sooner := resume True
      sooner ++ later

-- arrays changed after a resume
def arrays (): {Flip} List Nat :=
  let a := Array.replicate 4 0
  let b := a.set 0 7
  let x := flip "one"
  let c := if x then b.set 1 1 else b.set 2 2
  let y := flip "two"
  let d := if y then c.set 3 (c.getOr 1 9 + 10) else c
  d.toList

def stateArray (): {Flip, State (Array Nat)} List Nat :=
  State.modify (a => a.set 0 1)
  let x := flip "one"
  State.modify (a => a.set 1 (a.getOr 1 0 + (if x then 10 else 20)))
  State.modify (a => a.push 5)
  (State.get ()).toList

def mapped (): {Flip} List Nat := [1, 2, 3].map (n => if flip "n" then n else n * 100)

def folded (): {Flip} Nat := [1, 2, 3].foldLeft 0 (sum n => if flip "n" then sum + n else sum)

def maps (): {Flip} List (Nat, Nat) := ([(1, 1), (2, 2)].toMap.map (v => if flip "v" then v else 0)).toList

type Names = { first: Text, second: Text }

def order (): {Emit Text} Text :=
  def tell (t: Text): {Emit Text} Text :=
    Emit.emit t
    t
  let r := ({ first = tell "a", second = tell "b" }: Names)
  "${tell "c"}${r.second}${tell "d"}${r.first}"

def failing (): {Flip, Fail} Nat :=
  let x := flip "f"
  if x then Fail.fail "heads"
  3

-- the handler's clause catches what the rest does
def catching (prog: () → {Flip, Fail | e} Nat): {Fail | e} Nat :=
  handle prog() with
    | return x => x + 1
    | flip _, resume => Fail.recover (why => why.length * 100) (() => resume True) + resume False

-- the clause itself fails
def refusing (prog: () → {Flip | e} a): {Fail | e} a :=
  handle prog() with
    | return x => x
    | flip what, resume => if what == "no" then Fail.fail "refused ${what}" else resume True

-- goes on later: the questions are kept and answered last first
type Waiting (a: Type) =
  | Done (value: a)
  | Asked (what: Text) (next: Bool → Waiting a)

def suspend (prog: () → {Flip} a): Waiting a :=
  handle prog() with
    | return x => Done x
    | flip what, resume => Asked what (answer => resume answer)

def answer (bits: List Bool) (w: Waiting a): (List Text, Option a) := match w, bits with
  | Done x, _ => ([], Some x)
  | Asked what _, [] => ([what], None)
  | Asked what next, [b, ..more] =>
    let (said, r) := answer more (next b)
    ([what, ..said], r)

def main(): {IO} () :=
  IO.print "1 ${both arrays}"
  IO.print "2 ${backwards arrays}"
  IO.print "3 ${State.run (Array.replicate 2 0) (() => both stateArray) |> .snd}"
  IO.print "4 ${both (() => State.run (Array.replicate 2 0) stateArray) |> .map .snd}"
  IO.print "5 ${both mapped}"
  IO.print "6 ${backwards folded}"
  IO.print "7 ${both maps}"
  IO.print "9 ${both (() => Fail.toResult failing)}"
  IO.print "10 ${Fail.toResult (() => both failing)}"
  IO.print "11 ${Fail.toResult (() => catching failing)}"
  IO.print "12 ${Fail.toResult (() => refusing (() => (flip "yes", flip "no")))}"
  IO.print "13 ${refusing2 ()}"
  IO.print "8 ${Emit.toList order}"
  let w := suspend mapped
  IO.print "14 ${answer [True, False, True] w} ${answer [False] w} ${answer [False, False, False] w}"
  IO.print
    "15 ${State.run 0 (() => both (() => (State.modify (+ 1); let x := flip "x"; State.modify (* 2); (x, State.get ()))))}"
  IO.print
    "16 ${both (() => State.run 0 (() => (State.modify (+ 1); let x := flip "x"; State.modify (* 2); (x, State.get ()))))}"
  IO.print "17 ${Emit.toList (() => both (() => (Emit.emit "a"; let x := flip "x"; Emit.emit "b${x}"; x)))}"

def refusing2 (): Result Nat Text :=
  Fail.toResult (() => Fail.recover (why => why.length) (() => refusing (() => if flip "no" then 1 else 2)))
