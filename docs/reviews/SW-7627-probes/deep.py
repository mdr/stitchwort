# deep.py: one helper call inside the last, K deep, to find a depth the compiler can't take (SW-7627 review)
D = '/private/tmp/claude-550/s/318779087158/scratchpad/review-7627/s/'
for k in (100, 200, 400, 800, 1600, 1200, 2400, 8, 12, 16, 20, 24, 32, 48):
    e = 'j'
    for i in range(k): e = f'app (x => x % 7 + {e}) n'
    open(D + f'deep-{k}.sw', 'w').write(f'''import Std (List)
def app (f: Nat → Nat) (x: Nat): Nat := f x
def loop (i n acc: Nat): Nat := match i with
  | 0 => acc
  | Succ j => loop j n ((acc + {e}) % 1000003)
def main(): {{IO}} () :=
  let n := IO.readAll().length + 3
  IO.print "${{loop 20000 n 0}}"
''')
    e = 'j'
    for i in range(k): e = f'unless (j == {i} || n == {i + 9}) (u => {i % 5} + {e})'
    open(D + f'deepu-{k}.sw', 'w').write(f'''import Std (List)
def unless (b: Bool) (f: () → Nat): Nat := if b then 1 else f ()
def loop (i n acc: Nat): Nat := match i with
  | 0 => acc
  | Succ j => loop j n ((acc + {e}) % 1000003)
def main(): {{IO}} () :=
  let n := IO.readAll().length + 3
  IO.print "${{loop 20000 n 0}}"
''')
