"""bound.py OUT [KIND..]: writes bound.sw, loops that differ in one thing, each with a list between producer and
consumer ("l") and joined by hand ("j"). A variant's name is KIND-A-C-l or -j:
  KIND  map: one element in, one out; keep: a filter that keeps half; opt: a filterMap whose function is
        a call that returns an Option, kept in the loop's own body; split: the same as two functions;
        mapcall: map with a function that stays a call; keepcall: a filter whose test stays a call;
        usecall: map, where the consumer calls a function every turn; optin: filterMap with a function
        written in place; pair: map with a call that returns a pair, which the consumer takes apart
  A     extra values the consumer carries and reads every turn
  C     values the producer's function captures (joined, the loop carries them too)
bound.txt lists the variants to run: those of the KINDs, or all. All values are numbers. Every variant of a pair prints the same."""
import sys
KINDS, AS, CS = ("map", "keep", "opt", "split", "mapcall", "keepcall", "usecall", "optin", "pair"), (0, 2, 4, 6), (0, 2, 4)
CONSUMER = {"usecall": "usec", "pair": "usep"}
text = ["import Std (Fail, IO, List, Nat, Option, Text)", "",
 "def onOption (found: Option a) (none: () → b) (some: a → b): b := match found with", "  | None => none ()", "  | Some value => some value", "",
 "def halved: (x: Nat) → Option Nat", "  | Zero => None", "  | Succ x => if x % 2 == 0 then None else if x % 1048576 == 1048575 then Some 7 else if x % 524288 == 524287 then Some (x / 3 + x % 5) else Some (x / 2)", ""]
text += ["def mixed: (x: Nat) → Nat", "  | Zero => 5", "  | Succ x => if x % 1048576 == 1048575 then 7 else if x % 524288 == 524287 then x / 3 + x % 5 else x / 2", ""]
text += ["def paired: (x: Nat) → (Nat, Nat)", "  | Zero => (1, 2)", "  | Succ x => if x % 1048576 == 1048575 then (x, 7) else if x % 524288 == 524287 then (x / 3, x % 5) else (x / 2, x)", ""]
cases = []
for a in AS:
    s = [f"s{i}" for i in range(a)]; ps = "".join(f" ({n}: Nat)" for n in s); args = "".join(" " + n for n in s)
    add = "".join(" + " + n for n in s)
    text += [f"def usec{a}{ps}: List Nat → Nat → Nat", "  | [], sum => sum", f"  | [y, ..rest], sum => usec{a}{args} rest (mixed (sum + y{add}))", ""]
    text += [f"def usep{a}{ps}: List (Nat, Nat) → Nat → Nat", "  | [], sum => sum", f"  | [(y, z), ..rest], sum => usep{a}{args} rest (sum + y + z{add})", ""]
    text += [f"def use{a}{ps}: List Nat → Nat → Nat", "  | [], sum => sum", f"  | [y, ..rest], sum => use{a}{args} rest (sum + y{add})", ""]
    for c in CS:
        k = [f"c{i}" for i in range(c)]; kps = "".join(f" ({n}: Nat)" for n in k); kargs = "".join(" " + n for n in k)
        plus = "".join(" + " + n for n in k)
        for kind in KINDS:
            name = f"{kind}{a}{c}"; go = f"{name}{args}{kargs} rest"
            text += [f"def {name}{ps}{kps}: List Nat → Nat → Nat", "  | [], sum => sum"]
            if kind == "map": body = [f"  | [x, ..rest], sum => {go} (sum + (x{plus}){add})"]; make = f"xs.map (x => x{plus})"
            if kind == "keep": body = [f"  | [x, ..rest], sum => if (x{plus}) % 2 == 0 then {go} (sum + x{add}) else {go} sum"]; make = f"xs.filter (x => (x{plus}) % 2 == 0)"
            if kind == "mapcall": body = [f"  | [x, ..rest], sum => {go} (sum + mixed (x{plus}){add})"]; make = f"xs.map (x => mixed (x{plus}))"
            if kind == "keepcall": body = [f"  | [x, ..rest], sum => if mixed (x{plus}) % 2 == 0 then {go} (sum + x{add}) else {go} sum"]; make = f"xs.filter (x => mixed (x{plus}) % 2 == 0)"
            if kind == "usecall": body = [f"  | [x, ..rest], sum => {go} (mixed (sum + (x{plus}){add}))"]; make = f"xs.map (x => x{plus})"
            if kind == "optin": body = [f"  | [x, ..rest], sum => if (x{plus}) % 2 == 0 then {go} sum else {go} (sum + (x + 3){add})"]; make = f"xs.filterMap (x => if (x{plus}) % 2 == 0 then None else Some (x + 3))"
            if kind == "pair": body = [f"  | [x, ..rest], sum => match paired (x{plus}) with | (y, z) => {go} (sum + y + z{add})"]; make = f"xs.map (x => paired (x{plus}))"
            if kind == "opt": body = [f"  | [x, ..rest], sum => onOption (halved (x{plus})) (_ => {go} sum) (y => {go} (sum + y{add}))"]
            if kind == "split": body = [f"  | [x, ..rest], sum =>", f"    match halved (x{plus}) with", f"      | None => {go} sum", f"      | Some y => {go} (sum + y{add})"]
            if kind in ("opt", "split"): make = f"xs.filterMap (x => halved (x{plus}))"
            text += body + [""]
            values = " n" * a; captured = [f"(n + {i})" for i in range(c)]
            cases += [(f"{kind}-{a}-{c}-l", f"let list := {make.replace('c0', '(n + 0)').replace('c1', '(n + 1)').replace('c2', '(n + 2)').replace('c3', '(n + 3)')}\n    {CONSUMER.get(kind, 'use')}{a}{values} list 0"),
                      (f"{kind}-{a}-{c}-j", f"{name}{values} {' '.join(captured)} xs 0")]
text += ["def run (variant: Text) (xs: List Nat) (n: Nat): Nat := match variant with"]
for name, body in cases: text += [f'  | "{name}" =>', "    " + body]
text += ["  | _ => 0", "", "def repeat (variant: Text) (xs: List Nat): (left: Nat) → (sum: Nat) → Nat", "  | Zero, sum => sum",
 "  | Succ left, sum => repeat variant xs left (sum + run variant xs left)", "", "def main(): {IO, Fail} () :=", "  let xs := 0 ..< 200000",
 "  match IO.args() with", '    | [variant] => IO.print "${repeat variant xs 25 0}"', '    | _ => IO.print "a variant\'s name"', ""]
open(sys.argv[1] + "/bound.sw", "w").write("\n".join(text))
open(sys.argv[1] + "/bound.txt", "w").write("\n".join(n for n, _ in cases if len(sys.argv) < 3 or n.split("-")[0] in sys.argv[2:]))
