import sys
K=int(sys.argv[1]); mode=sys.argv[2]
o=['import Std (Bool, Fail, IO, List, Nat, Option, Pair, Result, State, Text)','''def num (r: Result Nat Text): Nat := match r with
  | Ok n => n
  | Err e => e.length''','''def parse (i: Nat) (x: Nat): {State Nat, Fail} Nat :=
  State.modify (s => (s * 3 + x) % 1009)
  Fail.ensure (State.get () % 7 ≠ i % 7) "p${i}"
  State.get () + i''']
if mode=='seq':   # one body, K catches after one another
  o.append('def body (x: Nat): {State Nat} Nat :=\n'+'\n'.join(f'  let v{i} := num (Fail.toResult (() => (State.modify (s => s + {i}); Fail.ensure (State.get () % {i+2} ≠ 1) "e{i}"; parse {i} {"v%d"%(i-1) if i else "x"})))' for i in range(K))+f'\n  v{K-1} + v0')
if mode=='match': # each result matched where it is, with the rest after it
  o.append('def body (x: Nat): {State Nat} Nat :=\n'+'\n'.join(f'  let v{i} := match Fail.toResult (() => parse {i} {"v%d"%(i-1) if i else "x"}) with\n    | Ok v => (State.modify (s => s + v); v)\n    | Err e => (State.put {i}; e.length)' for i in range(K))+f'\n  v{K-1} + v0')
if mode=='nest':  # K deep
  e='parse 0 x'
  for i in range(K): e=f'(let a{i} := num (Fail.toResult (() => {e})); State.modify (s => s + a{i}); Fail.ensure (a{i} % 5 ≠ 2) "n{i}"; parse {i+1} a{i})'
  o.append(f'def body (x: Nat): {{State Nat}} Nat := num (Fail.toResult (() => {e}))')
o.append('def main(): {IO} () := IO.print "${State.run (IO.args().length) (() => body 3)}"')
print('\n\n'.join(o))
