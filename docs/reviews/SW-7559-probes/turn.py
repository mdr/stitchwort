"""Instructions and cycles a turn of small loops, one operation each:
turn.py [NAME...], with STITCHWORT the compiler and OUT a folder to build in."""
import os, re, subprocess, sys

LOOPS = {
    'add': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go (k + rest) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 0 n))
''',
    'arr-copy': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go a (k + (a.copy.set 3 1).size) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) 0 n))
''',
    'arr-frec-set': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
type P = { x: Float, y: Nat, z: Float, a: Float, b: Float, c: Float, d: Float }
def zero: P := { x = 0.0, y = 0, z = 0.0, a = 0.0, b = 0.0, c = 0.0, d = 0.0 }
def go (a: Array P): Nat → Nat
  | Zero => (a.getOr 3 zero).y
  | Succ rest =>
    let p := a.getOr 3 zero
    go (a.set 3 { p | y = p.y + 1 }) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 zero) n))
''',
    'arr-get': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go a (k + a.getOr 3 0) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) 0 n))
''',
    'arr-map': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat): Nat → Nat
  | Zero => a.getOr 3 0
  | Succ rest => go (a.map (x => x + 1)) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) n))
''',
    'arr-miss': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def go (a: Array Nat) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go a (k + a.getOr 30 1) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) 0 n))
''',
    'arr-none': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go a (k + 1) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) 0 n))
''',
    'arr-opt': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go a (match a.get 3 with
    | Some x => k + x
    | None => k) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) 0 n))
''',
    'arr-rec-set': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
type P = { x: Nat, y: Nat, z: Nat }
def go (a: Array P): Nat → Nat
  | Zero => (a.getOr 3 { x = 0, y = 0, z = 0 }).y
  | Succ rest =>
    let p := a.getOr 3 { x = 0, y = 0, z = 0 }
    go (a.set 3 { p | y = p.y + 1 }) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 { x = 1, y = 1, z = 1 }) n))
''',
    'arr-rec': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
type P = { x: Nat, y: Nat, z: Nat }
def go (a: Array P) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go a (k + (a.getOr 3 { x = 0, y = 0, z = 0 }).y) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 { x = 1, y = 1, z = 1 }) 0 n))
''',
    'arr-set': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat): Nat → Nat
  | Zero => a.getOr 3 0
  | Succ rest => go (a.set 3 rest) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) n))
''',
    'arr-size': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go a (k + a.size) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) 0 n))
''',
    'arr-swap': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (a: Array Nat): Nat → Nat
  | Zero => a.getOr 3 0
  | Succ rest => go (a.swap 3 4) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go (Array.replicate 10 1) n))
''',
    'clos-fl': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def go (f: Float → Float) (x: Float): Nat → Float
  | Zero => x
  | Succ rest => go f (f x) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Float.toText (go (x => if n == 5 then x else x + 1.0) 0.0 n))
''',
    'd-loop-measure': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def go (n acc x: Nat): Nat decreasing n - x := if x < n then go n (acc + x) (x + 1) else acc

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go n 0 0))
''',
    'd-loop-partial': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def go (n acc x: Nat): {Partial} Nat := if x < n then go n (acc + x) (x + 1) else acc

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go n 0 0))
''',
    'd-loop-struct': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def go (acc x: Nat): Nat → Nat
  | Zero => acc
  | Succ rest => go (acc + x) (x + 1) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 0 0 n))
''',
    'div': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go (k + rest / 2) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 0 n))
''',
    'fl-args': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (x y: Float): Nat → Float
  | Zero => x + y
  | Succ rest =>
    let a := x * 1.0000001 + y * 0.5
    let b := y * 0.4999999 - x * 0.25
    let c := a * b + x
    let d := a - b * y
    go (c * 0.125 + a * 0.5) (d * 0.125 + b * 0.5) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Float.toText (go 1.0 2.0 n))
''',
    'fl-arr': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (p: Array Float): Nat → Float
  | Zero => p.getOr 0 0.0 + p.getOr 1 0.0
  | Succ rest =>
    let x := p.getOr 0 0.0
    let y := p.getOr 1 0.0
    let a := x * 1.0000001 + y * 0.5
    let b := y * 0.4999999 - x * 0.25
    let c := a * b + x
    let d := a - b * y
    go ((p.set 0 (c * 0.125 + a * 0.5)).set 1 (d * 0.125 + b * 0.5)) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Float.toText (go [1.0, 2.0].toArray n))
''',
    'fl-less': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (x y: Float) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => if x < y then go y x k rest else go y x (k + 1) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 1.0 2.0 0 n))
''',
    'fl-rec': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
type P = { x: Float, y: Float }
def go (p: P): Nat → Float
  | Zero => p.x + p.y
  | Succ rest =>
    let a := p.x * 1.0000001 + p.y * 0.5
    let b := p.y * 0.4999999 - p.x * 0.25
    let c := a * b + p.x
    let d := a - b * p.y
    go { x = c * 0.125 + a * 0.5, y = d * 0.125 + b * 0.5 } rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Float.toText (go { x = 1.0, y = 2.0 } n))
''',
    'int-add': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (k: Int): Nat → Int
  | Zero => k
  | Succ rest => go (k + 3) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Int.toText (go 0 n))
''',
    'int-less': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def go (x y: Int) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => if x < y then go y x k rest else go y x (k + 1) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 1 2 0 n))
''',
    'loop': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (x y: Float): Nat → Float
  | Zero => x + y
  | Succ rest => go y x rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Float.toText (go 1.0 2.0 n))
''',
    'mod': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go (k + rest % 2) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 0 n))
''',
    'mul': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => go (k + 3 * rest) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 0 n))
''',
    'nat-less': '''import Std (Array, Fail, Float, IO, Int, Nat, Text)
def go (x y: Nat) (k: Nat): Nat → Nat
  | Zero => k
  | Succ rest => if x < y then go y x k rest else go y x (k + 1) rest

def main(): {IO, Fail} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 1 2 0 n))
''',
    'p-fold-def': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def halve (n k: Nat): {Partial} Nat := if n <= 1 then k else halve (n / 2) (k + 1)
def pstep (acc x: Nat): {Partial} Nat := acc + halve 1 x
def total (n: Nat): {Partial} Nat := (0 ..< n).foldLeft 0 pstep

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (total n))
''',
    'p-fold-partial': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def halve (n k: Nat): {Partial} Nat := if n <= 1 then k else halve (n / 2) (k + 1)
def pstep (acc x: Nat): {Partial} Nat := acc + halve 1 x

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText ((0 ..< n).foldLeft 0 pstep))
''',
    'p-fold-pure': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def step (acc x: Nat): Nat := acc + x

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText ((0 ..< n).foldLeft 0 step))
''',
    'p-list-partial': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def halve (n k: Nat): {Partial} Nat := if n <= 1 then k else halve (n / 2) (k + 1)
def pstep (acc x: Nat): {Partial} Nat := acc + halve 1 x
def go (acc: Nat): List Nat → {Partial} Nat
  | [] => acc
  | [x, ..xs] => go (pstep acc x) xs

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 0 (0 ..< n)))
''',
    'p-loop-partial': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def halve (n k: Nat): {Partial} Nat := if n <= 1 then k else halve (n / 2) (k + 1)
def pstep (acc x: Nat): {Partial} Nat := acc + halve 1 x
def go (acc x: Nat): Nat → {Partial} Nat
  | Zero => acc
  | Succ rest => go (pstep acc x) (x + 1) rest

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (go 0 0 n))
''',
    'p-map-def': '''import Std (Array, Fail, Float, IO, Int, List, Nat, Text)
def halve (n k: Nat): {Partial} Nat := if n <= 1 then k else halve (n / 2) (k + 1)
def pstep (acc x: Nat): {Partial} Nat := acc + halve 1 x
def total (n: Nat): {Partial} Nat := ((0 ..< n).map (x => halve 1 x)).length

def main(): {IO, Fail, Partial} () :=
  let n := match IO.args() with
    | [text] => Fail.need text.toNat "a number"
    | _ => 1000000
  IO.print (Nat.toText (total n))
''',
}


def cost(exe, turns):
    best = None
    for _ in range(3):
        done = subprocess.run(['/usr/bin/time', '-l', exe, str(turns)], capture_output=True, text=True)
        found = [int(re.search(rf'(\d+)\s+{what}', done.stderr)[1]) for what in ('instructions retired', 'cycles elapsed')]
        best = found if best is None else [min(a, b) for a, b in zip(best, found)]
    return best


for name in sys.argv[1:] or LOOPS:
    path = os.path.join(os.environ['OUT'], name)
    open(path + '.sw', 'w').write(LOOPS[name])
    subprocess.run([os.environ['STITCHWORT'], 'build', '--native', '--optimize', path + '.sw', '-o', path], check=True, capture_output=True)
    few, many = cost(path, 1000), cost(path, 1001000)
    print(f'{name:16} {(many[0] - few[0]) / 1e6:7.0f} instructions {(many[1] - few[1]) / 1e6:7.1f} cycles a turn', flush=True)
