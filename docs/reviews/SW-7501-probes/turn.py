"""gen3.py OUT: turn3.sw, loops that take apart a call's result, in forms that differ in one thing.
  l    a list between filterMap and the sum          j    joined: match on the Option the call returns
  n    joined: the call returns a Nat (0 for None, y + 1 for Some y), matched the same way
  p    joined: the call returns the Nat itself, None as an odd test in the loop
  f    joined: the call is given the loop's two ways on as closures (continuation form)
  A    numbers carried."""
import sys
t=["import Std (Fail, IO, List, Nat, Option, Text)","",
"def onOption (found: Option a) (none: () → b) (some: a → b): b := match found with","  | None => none ()","  | Some value => some value","",
"def onCode (found: Nat) (none: () → b) (some: Nat → b): b := match found with","  | Zero => none ()","  | Succ value => some value","",
"def halved: (x: Nat) → Option Nat","  | Zero => None","  | Succ x => if x % 2 == 0 then None else if x % 1048576 == 1048575 then Some (x / 7) else if x % 524288 == 524287 then Some (x / 3 + x % 5) else Some (x / 2)","",
"def coded: (x: Nat) → Nat","  | Zero => 0","  | Succ x => if x % 2 == 0 then 0 else if x % 1048576 == 1048575 then x / 7 + 1 else if x % 524288 == 524287 then x / 3 + x % 5 + 1 else x / 2 + 1",""]
names=[]; run=[]
for a in (0,2,4,6):
    s=[f"s{i}" for i in range(a)]; ps="".join(f" ({n}: Nat)" for n in s); args="".join(" "+n for n in s); add="".join(" + "+n for n in s)
    t+=[f"def use{a}{ps}: List Nat → Nat → Nat","  | [], sum => sum",f"  | [y, ..rest], sum => use{a}{args} rest (sum + y{add})",""]
    t+=[f"def j{a}{ps}: List Nat → Nat → Nat","  | [], sum => sum",f"  | [x, ..rest], sum => onOption (halved x) (_ => j{a}{args} rest sum) (y => j{a}{args} rest (sum + y{add}))",""]
    t+=[f"def n{a}{ps}: List Nat → Nat → Nat","  | [], sum => sum",f"  | [x, ..rest], sum => onCode (coded x) (_ => n{a}{args} rest sum) (y => n{a}{args} rest (sum + y{add}))",""]
    v=" n"*a
    for k,b in (("l",f"use{a}{v} (xs.filterMap (x => halved x)) 0"),("j",f"j{a}{v} xs 0"),("n",f"n{a}{v} xs 0"),("m",f"use{a}{v} (xs.filterMap (x => onCode (coded x) (_ => None) (y => Some y))) 0")):
        names.append(f"{k}{a}"); run.append(f'  | "{k}{a}" => {b}')
t+=["def run (variant: Text) (xs: List Nat) (n: Nat): Nat := match variant with"]+run+["  | _ => 0","",
"def repeat (variant: Text) (xs: List Nat): (left: Nat) → (sum: Nat) → Nat","  | Zero, sum => sum","  | Succ left, sum => repeat variant xs left (sum + run variant xs left)","",
"def main(): {IO, Fail} () :=","  let xs := 0 ..< 200000","  match IO.args() with",'    | [variant] => IO.print "${repeat variant xs 50 0}"','    | _ => IO.print "a variant\'s name"',""]
open(sys.argv[1]+"/turn3.sw","w").write("\n".join(t)); open(sys.argv[1]+"/turn3.txt","w").write(" ".join(names))
