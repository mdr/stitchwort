# E-PROOF-ONLY: `reify`, or a row taken apart, where the answer would run

`reify` and the library's row-taking definitions (`Effect.Comp`'s constructors and eliminators, `Effect.bind`, `Effect.translate`, `Effect.runPure`) look at how a computation is built, so an answer computed from them would depend on the representation rather than the meaning. They may be used only where what they compute is never run: in a `theorem`, or a `def` whose declared type ends in `Prop` or a type. The label says which case this is (`this declaration computes data, so this would run`), and the fix is to state what you need as a theorem and `reify` there, or to act on a failure at run time with a handler such as `Fail.toResult`.

```sw broken
import Std (Fail)

def finished (t: () → {Fail} a): Bool :=
  match reify t with
    | return x => True
    | Fail.stop msg, _ => False
```

```sw fixed
import Std (Fail)

def finished (t: () → {Fail} a): Bool :=
  match Fail.toResult t with
    | Ok x => True
    | Err msg => False
```
