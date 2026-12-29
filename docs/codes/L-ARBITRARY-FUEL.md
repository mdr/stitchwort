# L-ARBITRARY-FUEL: A guessed fuel whose running out is an ordinary answer

A hint: a `Nat` parameter the function matches as `Zero` or `Succ p` and passes on only as `p`, in the same place, to itself (a fuel, whatever its name), which every call from the namespace's programs gives a number literal or a constant whose body is one, and whose `Zero` arm is an ordinary value rather than a failure, `None` or an `Err`, where some counting arm can stop early (an `if`, a `match` or a guard). The number is a guess, and an input that needs more steps silently gets the fallback as its answer: a partial function in disguise. Instead use `decreasing` with a measure, compute the fuel from the input and prove it enough, or make running out a failure the caller handles (docs/proposals/fuel.md §4). Where the fuel is proved enough, `@[allow "arbitrary-fuel"] -- why` silences the hint. It has no quick fix, since each of those needs the author.

Left alone: a `Zero` arm that performs an action (it names an operation of an ability other than `Fail`, or a definition with such an ability: `Zero, socket => Net.close socket`), since the number is then how many turns the caller asked for; a definition with `decreasing`; a fuel that is also used for something else; a recursion that nothing stops early (`power 3 x`: the number is how many times, not a cap); one called from a theorem or a test only (they say what the function does, they don't run it); and any definition with a call that computes its fuel, passes the function on as a value, calls it as a dot call or gives the fuel by name, since then the fuel may not be a guess. A call from another namespace isn't seen.

```sw broken
import Std (Nat)

def halvings: (fuel: Nat) → (n: Nat) → Nat
  | Zero, _ => 0
  | Succ fuel, n => if n == 0 then 0 else Succ (halvings fuel (n / 2))

def bits (n: Nat): Nat := halvings 64 n
```

```sw fixed
import Std (Nat, Option)

def halvings: (fuel: Nat) → (n: Nat) → Option Nat
  | Zero, _ => None
  | Succ fuel, n => if n == 0 then Some 0 else (halvings fuel (n / 2)).map Succ

def bits (n: Nat): Option Nat := halvings 64 n
```
