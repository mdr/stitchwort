# W-ARRAY-COPY: An array change that copies the array

A warning. `set`, `push` and `pop` (and a function of the program that changes an array parameter, such as one calling `set` on it, or the array field of a record parameter) change the array in place only when nothing else holds it; otherwise they copy the whole array first, O(size), and a loop of such changes is quadratic. The check finds where that happens and says what still holds the array: a use of it afterwards, a lambda that captured it, the record it is a field of, a top-level constant, or a callback's caller that may keep it (a verdict the check can't always settle: `stitchwort run --machine --profile` reports the copies a run really makes). The program's answer is the same either way, so nothing is refused. Make the change the array's last use (read what you need first, then pass the new array on), or write `array.copy` before the change where keeping both versions is meant: a change of the copy is in place, and to a proof `array.copy = array` (`Array.copyEq`). Uses inside proofs don't count. A call whose result type can't contain an array (a `Nat`, a `Bool`, a `Text`, any type with no `Array` inside and no type variable or function type, a type variable counting as the type it stands for at the call, so `queue.insert key` on a `Set Nat` too) holds nothing of what it was given, so reading with it before the change is fine: `(let r := game.peek; game.say r)` changes `game`'s array in place when `peek` returns a `Nat`. A call whose result may hold the array (it returns the record, a `List (Array a)`, a polymorphic `a`) still counts as a hold. A field read with a dot (`game.lastSeen.set …`) takes the field as a `match` does: at the record's last use the array is unshared if the record was, so `{ game | lastSeen = game.lastSeen.set last turn }` changes it in place; with the same field read again afterwards, or the whole record used afterwards, the record still holds the array and the change copies, while reading another field of the record afterwards (`{ cells = game.cells.set i x, turn = game.turn }`, or `match game with | { cells, turn } => (cells.set i x).size + game.turn`) holds nothing. The check only drives the time charges and this warning: the runtimes copy by reference count, so a wrong verdict understates a cost and never changes a result. A function stored in a record (a record of functions, such as `Graph.Costs`) that changes its parameter gets no warning: whether it copies depends on how the record's users call it, which the check can't see.

```sw broken
import Std (Array, Nat)

def setAndCompare (array: Array Nat) (i: Nat): Bool := (array.set i 0).getOr i 1 == array.getOr i 1
```

```sw fixed
import Std (Array, Nat)

def setAndCompare (array: Array Nat) (i: Nat): Bool := (array.copy.set i 0).getOr i 1 == array.getOr i 1
```
