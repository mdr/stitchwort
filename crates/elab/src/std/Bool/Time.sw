--| How many calls an `if` makes (docs/syntax.md, "Time functions"). `&&` and
--| `||` are `if`s too, so a cost proof through any of them with a branch
--| that costs something comes here.
-- A file of its own, so that programs that never name a time function
-- don't check these.

--| An `if` (and so `&&` and `||`, which are each one) costs one call and
--| the branch taken: at most `most + 1`, when either branch costs at most
--| `most`. `trueTime` and `falseTime` are what the branches cost.
theorem Bool.ifThenElseTimeAtMost ∀ [a: Type] (cond: Bool) (ifTrue ifFalse: Unit → a)
    (trueTime falseTime: Unit → Nat) (most: Nat)
    (mostTrue: trueTime () ≤ most)
    (mostFalse: falseTime () ≤ most):
    Bool.ifThenElse.time cond ifTrue ifFalse trueTime falseTime ≤ most + 1 :=
  match cond with
    | True => arithmetic [mostTrue]
    | False => arithmetic [mostFalse]
