--| A cache that fills as it goes, for a recursion that asks itself for
--| answers it has often worked out already. The recursion is written as one
--| step, which asks for the answers it needs with `Recall.recall`;
--| [`Memo.fix`] works each key out once, keeping the answers in a map it
--| threads through. [`Recall.unfold`] is the same recursion without the
--| cache, and what proofs talk about: [`Memo.fixSound`] and
--| [`Memo.fixComplete`] say the two agree. `depth` bounds how deep recalls
--| nest, so every step terminates; a step that needs more gives `None`.
-- A file of its own, after `Function.sw`, so programs that never memoise
-- don't check its lemmas (docs/proposals/memoise.md).

import Effect.AlwaysTreeOf (AlwaysCall)

--| Asking for the answer at another key: the one operation a memoised step
--| uses. `Recall.recall key` gives the answer at `key`, however it is worked
--| out (from the cache, or by running the step again there).
--|
--| ```
--| import Std (Memo, Recall)
--|
--| def fibonacciStep (n: Nat): {Recall Nat Nat} Nat := match n with
--|   | 0 => 0
--|   | 1 => 1
--|   | Succ (Succ m) => Recall.recall (Succ m) + Recall.recall m
--| ```
ability Recall (k v: Type) where
  recall: k → {Recall k v} v

--| The answer at `key`, with the answers known so far in `seen`: read from
--| `seen`, or worked out by `step` and added. `depth` bounds how deep the
--| recalls may nest; past it the answer is `None` (a cycle, or too small a
--| bound), and nothing below is kept.
def Memo.answer [auto ord: Ord k] (step: k → {Recall k v} v):
    (depth: Nat) → (seen: Map k v) → (key: k) → Pair (Map k v) (Option v)
  | Zero, seen, key => (seen, seen.get key)
  | Succ depth, seen, key =>
    match seen.get key with
      | Some value => (seen, Some value)
      | None =>
        match Recall.caching (Memo.answer step depth) (() => step key) seen with
          | (after, Some value) => (after.insert key value, Some value)
          | (after, None) => (after, None)

--| Runs `prog` from the cache `seen`, answering each recall with `answer`,
--| which may add to the cache; `None` as soon as an answer is missing.
def Recall.caching (answer: s → k → Pair s (Option v)) (prog: () → {Recall k v} a): s → Pair s (Option a) :=
  handle prog() with
    | return value => known => (known, Some value)
    | Recall.recall inner, resume => known =>
      match answer known inner with
        | (after, Some value) => resume value after
        | (after, None) => (after, None)

--| `step`'s answer at `key`, each key it recalls worked out once, with
--| recalls nested at most `depth` deep. `None` when the recursion nests
--| deeper than `depth` (a cycle, or too small a bound). Unlike
--| [`Function.memoiseOn`], the keys need not be known beforehand: the cache
--| fills as the recursion asks.
--|
--| ```
--| def big: Option Nat := Memo.fix (depth := 101) fibonacciStep 100
--| -- big = Some 354224848179261915075 (the plain recursion would not finish)
--| ```
def Memo.fix [auto ord: Ord k] (depth: Nat) (step: k → {Recall k v} v) (key: k): Option v :=
  (Memo.answer step depth Map.empty key).snd

--| The same answer without a cache: every recall works its key out again.
--| This is the function a `Memo` remembers, and what proofs talk about.
--|
--| ```
--| def small: Option Nat := Recall.unfold fibonacciStep 10 7
--| -- small = Some 13, the same as Memo.fix (depth := 10) fibonacciStep 7
--| ```
def Recall.unfold (step: k → {Recall k v} v): (depth: Nat) → (key: k) → Option v
  | Zero, _ => None
  | Succ depth, key => Recall.answering (Recall.unfold step depth) (() => step key)

--| Runs `prog`, answering each recall from `answer`; `None` as soon as an
--| answer is missing.
@[allow "option-map"] -- tried as `answer inner |> .flatMap resume`: `resume` performs `Recall`, so the clause becomes an `Effect.translate` term, and `answeringFold`, `answeringKeeps` and `answeringKeepsTree` no longer find `Recall.answering` in their goals
def Recall.answering (answer: k → Option v) (prog: () → {Recall k v} a): Option a :=
  handle prog() with
    | return value => Some value
    | Recall.recall inner, resume =>
      match answer inner with
        | Some value => resume value
        | None => None

--| A sum of recalled answers, each put through `f`, is the sum of the
--| answers when every one is there.
theorem Recall.answeringFold ∀ (answer: k → Option v) (key: a → k) (f: a → v → Nat) (xs: List a) (acc: Nat):
    Recall.answering answer (() => xs.foldLeft acc (total x => total + f x (Recall.recall (key x))))
      = (xs.map (x => answer (key x) |> .map (f x)) |> List.allSome |> .map (ys => ys.foldLeft acc Nat.add)) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      match found: answer (key x) with
        | None => byComputing
        | Some value =>
          rewrite Recall.answeringFold answer key f rest (acc + f x value) then
            match List.allSome (rest.map (x => answer (key x) |> .map (f x))) with
              | None | Some _ => byComputing

--| Answering from `bigger`, which has every answer `smaller` has, gives
--| every result answering from `smaller` gives. By induction on `prog`'s
--| tree.
theorem Recall.answeringKeepsTree ∀ (smaller bigger: k → Option v)
    (keeps: ∀ (key: k) (value: v) => smaller key = Some value → bigger key = Some value) (prog: () → {Recall k v} b)
    (tree: Effect.AlwaysTree (x => Unit) (prog ())) (result: b)
    (found: Recall.answering smaller prog = Some result):
    Recall.answering bigger prog = Some result :=
  match reify prog with
    | return x => found
    | Recall.recall inner, q =>
      match tree with
        | AlwaysCall later =>
          match e: smaller inner with
            | Some value =>
              rewrite keeps inner value e then
                Recall.answeringKeepsTree smaller bigger keeps (() => q value) (later value) result found

--| `answeringKeepsTree` for every `prog`.
theorem Recall.answeringKeeps ∀ (smaller bigger: k → Option v)
    (keeps: ∀ (key: k) (value: v) => smaller key = Some value → bigger key = Some value)
    (prog: () → {Recall k v} b) (result: b)
    (found: Recall.answering smaller prog = Some result):
    Recall.answering bigger prog = Some result :=
  Recall.answeringKeepsTree smaller bigger keeps prog
    (Effect.Always.tree (x => Unit) (prog ()) (Effect.alwaysUnit (prog ())))
    result
    found

--| An answer found at one depth is found one deeper.
theorem Recall.unfoldDeeper ∀ (step: k → {Recall k v} v) (depth: Nat) (key: k) (value: v)
    (found: Recall.unfold step depth key = Some value):
    Recall.unfold step (Succ depth) key = Some value :=
  match depth with
    | Succ depth =>
      Recall.answeringKeeps
        (Recall.unfold step depth)
        (Recall.unfold step (Succ depth))
        (Recall.unfoldDeeper step depth)
        (() => step key)
        value
        found

--| An answer found at one depth is found at every greater one.
theorem Recall.unfoldLater ∀ (step: k → {Recall k v} v) (depth more: Nat) (key: k) (value: v)
    (found: Recall.unfold step depth key = Some value):
    Recall.unfold step (depth + more) key = Some value :=
  match more with
    | 0 => rewrite Nat.addZero depth then found
    | Succ more =>
      Recall.unfoldDeeper step (depth + more) key value (Recall.unfoldLater step depth more key value found)

--| Two depths that both give an answer give the same one.
theorem Recall.unfoldUnique ∀ (step: k → {Recall k v} v) (first second: Nat) (key: k) (one other: v)
    (atFirst: Recall.unfold step first key = Some one)
    (atSecond: Recall.unfold step second key = Some other):
    one = other :=
  Option.someInjective
    (Eq.trans
      (Recall.unfoldLater step first second key one atFirst).flipped
      (rewrite Nat.addComm first second then Recall.unfoldLater step second first key other atSecond))

--| Every entry of `seen` is the uncached answer at its key, at some depth.
def Memo.Sound [auto ord: Ord k] (step: k → {Recall k v} v) (seen: Map k v): Prop :=
  ∀ (key: k) (value: v) => seen.get key = Some value → ∃ (depth: Nat) => Recall.unfold step depth key = Some value

--| A step's answers from a cache: the cache after is sound, and an answer
--| is the uncached one at some depth.
def Memo.Answers [auto ord: Ord k] (step: k → {Recall k v} v) (seen: Map k v)
    (key: k) (result: Pair (Map k v) (Option v)):
    Prop :=
  Memo.Sound step result.fst
    ∧ ∀ (value: v) => result.snd = Some value → ∃ (depth: Nat) => Recall.unfold step depth key = Some value

--| Running `prog` with a cache, answering recalls soundly, keeps the cache
--| sound, and its result is the uncached one at some depth. By induction on
--| `prog`'s tree.
theorem Recall.cachingSoundTree ∀ [auto ord: Ord k]
    (step: k → {Recall k v} v) (answer: Map k v → k → Pair (Map k v) (Option v))
    (answers: ∀ (seen: Map k v) (key: k) => Memo.Sound step seen → Memo.Answers step seen key (answer seen key))
    (prog: () → {Recall k v} a)
    (tree: Effect.AlwaysTree (x => Unit) (prog ())) (seen: Map k v)
    (sound: Memo.Sound step seen):
    Memo.Sound step (Recall.caching answer prog seen).fst
      ∧ ∀ (result: a) => (Recall.caching answer prog seen).snd = Some result
        → ∃ (depth: Nat) => Recall.answering (Recall.unfold step depth) prog = Some result :=
  match reify prog with
    | return x => Both sound (result found => Witness 0 found)
    | Recall.recall inner, q =>
      match tree with
        | AlwaysCall later =>
          match e: answer seen inner with
            | (after, None) =>
              let facts: Memo.Answers step seen inner (after, None) := rewrite <- e then answers seen inner sound
              match facts with
                | Both afterSound _ =>
                  Both afterSound (result found => Void.impossible (Option.noneNotSome result found))
            | (after, Some value) =>
              let facts: Memo.Answers step seen inner (after, Some value) := rewrite <- e then answers seen inner sound
              match facts with
                | Both afterSound valueFound =>
                  match valueFound value byComputing with
                    | Witness first atFirst =>
                      match Recall.cachingSoundTree step answer answers
                        (() => q value)
                        (later value)
                        after
                        afterSound with
                        | Both laterSound results => Both laterSound (result found =>
                          match results result found with
                            | Witness second rest =>
                              Witness
                                (first + second)
                                (rewrite Recall.unfoldLater step first second inner value atFirst then
                                  Recall.answeringKeeps
                                    (Recall.unfold step second)
                                    (Recall.unfold step (first + second))
                                    (key found atSecond =>
                                      rewrite Nat.addComm first second then
                                        Recall.unfoldLater step second first key found atSecond)
                                    (() => q value)
                                    result
                                    rest))

--| `Memo.answer` from a sound cache leaves it sound, and its answer is the
--| uncached one at some depth. By induction on the depth: a cache hit is
--| sound already, and a new entry is the step run with sound answers
--| (`Recall.cachingSoundTree`), which is the uncached step one level up.
theorem Memo.answerSound ∀ [auto ord: Ord k] (step: k → {Recall k v} v) (depth: Nat) (seen: Map k v) (key: k)
    (sound: Memo.Sound step seen):
    Memo.Answers step seen key (Memo.answer step depth seen key) :=
  match depth with
    | Zero => Both sound (value found => sound key value found)
    | Succ depth =>
      match cached: seen.get key with
        | Some value => Both sound (other found => sound key other (Eq.trans cached found))
        | None =>
          let ran :=
            Recall.cachingSoundTree step
              (Memo.answer step depth)
              (seen' key' sound' => Memo.answerSound step depth seen' key' sound')
              (() => step key)
              (Effect.Always.tree (x => Unit) (step key) (Effect.alwaysUnit (step key)))
              seen
              sound
          match e: Recall.caching (Memo.answer step depth) (() => step key) seen with
            | (after, None) =>
              match ran with
                | Both afterSound _ => Both afterSound (value found => Void.impossible (Option.noneNotSome value found))
            | (after, Some value) =>
              match ran with
                | Both afterSound results =>
                  match results value byComputing with
                    | Witness found atFound =>
                      Both
                        (other answer there =>
                          match Map.getInsertCases after key value other answer there with
                            | Inl (Both same equal) => Witness (Succ found) (rewrite same, equal then atFound)
                            | Inr old => afterSound other answer old)
                        (answer same => Witness (Succ found) (rewrite <- same then atFound))

--| Running `prog` with a cache whose answers include every answer of
--| `plain` gives every result answering from `plain` gives. By induction on
--| `prog`'s tree.
theorem Recall.cachingCompleteTree ∀ [auto ord: Ord k] (step: k → {Recall k v} v)
    (plain: k → Option v) (answer: Map k v → k → Pair (Map k v) (Option v))
    (answers: ∀ (seen: Map k v) (key: k) => Memo.Sound step seen → Memo.Answers step seen key (answer seen key))
    (complete: ∀ (seen: Map k v) (key: k) (value: v) => Memo.Sound step seen
      → plain key = Some value
      → (answer seen key).snd = Some value) (prog: () → {Recall k v} a)
    (tree: Effect.AlwaysTree (x => Unit) (prog ())) (seen: Map k v)
    (sound: Memo.Sound step seen) (result: a)
    (found: Recall.answering plain prog = Some result):
    (Recall.caching answer prog seen).snd = Some result :=
  match reify prog with
    | return x => found
    | Recall.recall inner, q =>
      match tree with
        | AlwaysCall later =>
          match e: plain inner with
            | Some value =>
              let gives := complete seen inner value sound e
              let facts := answers seen inner sound
              match a: answer seen inner with
                | (after, Some given) =>
                  match facts with
                    | Both afterSound _ =>
                      rewrite Option.someInjective gives then
                        Recall.cachingCompleteTree step plain answer answers complete
                          (() => q value)
                          (later value)
                          after
                          afterSound
                          result
                          found

--| From a sound cache, `Memo.answer` finds every answer the uncached
--| recursion finds at the same depth. By induction on the depth: a cache
--| hit agrees by `Recall.unfoldUnique`, and a miss runs the step with
--| answers that include the uncached ones (`Recall.cachingCompleteTree`).
theorem Memo.answerComplete ∀ [auto ord: Ord k] (step: k → {Recall k v} v) (depth: Nat) (seen: Map k v) (key: k)
    (sound: Memo.Sound step seen) (value: v)
    (found: Recall.unfold step depth key = Some value):
    (Memo.answer step depth seen key).snd = Some value :=
  match depth with
    | Succ depth =>
      match cached: seen.get key with
        | Some known =>
          match sound key known cached with
            | Witness other atOther => rewrite Recall.unfoldUnique step other (Succ depth) key known value atOther found
        | None =>
          let gives :=
            Recall.cachingCompleteTree step
              (Recall.unfold step depth)
              (Memo.answer step depth)
              (seen' key' sound' => Memo.answerSound step depth seen' key' sound')
              (seen' key' value' sound' found' => Memo.answerComplete step depth seen' key' sound' value' found')
              (() => step key)
              (Effect.Always.tree (x => Unit) (step key) (Effect.alwaysUnit (step key)))
              seen
              sound
              value
              found
          match e: Recall.caching (Memo.answer step depth) (() => step key) seen with
            | (after, Some given) => gives

--| A memoised answer is the uncached one at some depth, so a fact about
--| `Recall.unfold step` carries over to `Memo.fix`. From `Memo.answerSound`
--| with the empty cache.
theorem Memo.fixSound ∀ [auto ord: Ord k] (depth: Nat) (step: k → {Recall k v} v) (key: k) (value: v)
    (found: Memo.fix depth step key = Some value):
    ∃ (depth: Nat) => Recall.unfold step depth key = Some value :=
  match Memo.answerSound step depth Map.empty key (key' value' there =>
    Void.impossible (Option.noneNotSome value' there)) with
    | Both _ answers => answers value found

--| The memo finds every answer the uncached recursion finds at its depth, so
--| `Memo.fix` loses nothing by caching. From `Memo.answerComplete` with the
--| empty cache.
theorem Memo.fixComplete ∀ [auto ord: Ord k] (depth: Nat) (step: k → {Recall k v} v) (key: k) (value: v)
    (found: Recall.unfold step depth key = Some value):
    Memo.fix depth step key = Some value :=
  Memo.answerComplete step depth Map.empty key
    (key' value' there => Void.impossible (Option.noneNotSome value' there))
    value
    found

--| Fibonacci numbers, each recalling the two before: the step the tests run.
def Memo.fibonacciStep (n: Nat): {Recall Nat Nat} Nat := match n with
  | 0 => 0
  | 1 => 1
  | Succ (Succ m) => Recall.recall (Succ m) + Recall.recall m

test "a memo works each key out once" := Memo.fix (depth := 101) Memo.fibonacciStep 100 == Some 354224848179261915075
test "too shallow a depth gives no answer" := Memo.fix (depth := 5) Memo.fibonacciStep 10 == None
test "the plain recursion agrees" := Recall.unfold Memo.fibonacciStep 10 7 == Some 13
