# L-LENGTH-IN-LOOP: A list counted at every step

A hint: `xs.length` (or `List.length xs`, the library's) taken inside an argument of a recursive call that passes the parameter `xs` on changed, or on the accumulator of a `foldLeft` step, walks the whole list every time. A loop that does so at each item costs the square of the list's size, and nothing says so until the input grows.

Carry the count down as an extra parameter, started once outside the loop. There is no quick fix: where the count starts depends on the code.

The hint stays silent for a length taken once outside the loop or in a base case, for the length of a parameter the recursion leaves as it is, for a user's own `length`, and in a theorem or a `Prop`-valued definition. Allow it with `@[allow "length-in-loop"]` where the list is known to be short.

```sw broken
import Std (List, Nat, Text)

def number (items: List Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => number rest ["${done.length + 1}. ${item}", ..done]
```

```sw fixed
import Std (List, Nat, Text)

def number (items: List Nat) (next: Nat) (done: List Text): List Text := match items with
  | [] => done.reverse
  | [item, ..rest] => number rest (next + 1) ["${next}. ${item}", ..done]
```
