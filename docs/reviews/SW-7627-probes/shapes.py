# shapes.py: nests of user higher-order helpers at sizes 10, 20, 40, 80 (SW-7627 review)
D = '/private/tmp/claude-550/s/318779087158/scratchpad/review-7627/s/'
HEAD = '''import Std (List, Option)
def pick (b: Bool) (x: Nat): Option Nat := if b then Some x else None
def step (o: Option Nat) (f: Nat → Nat): Nat := f (match o with
  | Some x => x + 1
  | None => 0)
def orElseO (o: Option Nat) (f: () → Option Nat): Option Nat := match o with
  | Some x => Some x
  | None => f ()
def andThenO (o: Option Nat) (f: Nat → Option Nat): Option Nat := match o with
  | Some x => f x
  | None => None
def app (f: Nat → Nat) (x: Nat): Nat := f x
def both (f: Nat → Nat) (x: Nat): Nat := f x + f (x + 1)
def when2 (b: Bool) (f: Nat → Nat) (x: Nat): Nat := if b then f x else x
def mk (k: Nat) (f: Nat → Nat): Nat → Nat := if k == 0 then f else (y => f (y + k))
def get (o: Option Nat): Nat := match o with
  | Some x => x * 3 + 1
  | None => 7
'''
def prog(name, e):
    open(D + name + '.sw', 'w').write(HEAD + f'''def loop (i n acc: Nat): Nat := match i with
  | 0 => acc
  | Succ j => loop j n ((acc + {e}) % 1000003)
def main(): {{IO}} () :=
  let n := IO.readAll().length + 3
  IO.print "${{loop 20000 n 0}}"
''')
for k in (10, 20, 40, 80, 6, 8, 12, 14, 16, 24, 30):
    e = 'j'
    for i in range(k): e = f'step (pick (j % {i+2} == n) (j + {i})) (x{i} => x{i} + {e})'
    prog(f'argmatch-{k}', '(' + e + ')')
    e = 'None'
    for i in range(k): e = f'orElseO (pick (j % {i+2} == n + {i}) (j + {i})) (u => {e})'
    prog(f'orelse-{k}', f'get ({e})')
    e = 'Some (j + n)'
    for i in range(k): e = f'andThenO (pick (j % {i+2} != n + {i}) (j + {i})) (x{i} => {e.replace("j + n", "j + n + x%d" % i, 1) if i == 0 else e})'
    prog(f'andthen-{k}', f'get ({e})')
    e = 'j'
    for i in range(k): e = f'when2 (j % {i+2} == n || acc == {i}) (x => x * {i+2} % 1009) (when2 (j < {i}) (x => x + {e}) n)' if i % 4 == 3 else f'when2 (j % {i+2} == n || acc == {i}) (x => x * {i+2} % 1009 + {e}) n'
    prog(f'when-{k}', '(' + e + ')')
    e = 'j'
    for i in range(k): e = f'both (x => app (y => y + x * {i+1} % 13) ({e})) n' if i % 10 == 9 else f'app (x => app (y => y + x * {i+1} % 13) ({e})) n'
    prog(f'bothapp-{k}', '(' + e + ')')
    e = 'j'
    for i in range(k): e = f'app (mk (n + {i}) (x => x + {e} % 17)) {i}'
    prog(f'mk-{k}', '(' + e + ')')
    e = 'Some (j + n)'
    for i in range(k): e = f'({e}).map (x => x + {i}) |> .orElse (pick (j == {i}) n)' if False else f'(andThenO ({e}) (x => pick (x % {i+2} != 1) (x + {i})))'
    prog(f'pipe-{k}', f'get ({e})')
