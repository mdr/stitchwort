--| `Fail`: give up on a computation and say why, as an exception with a
--| message does in Unison or Koka. Code that may fail says `{Fail}` in its
--| row and fails with `fail msg`, or reads an `Option` with `need o msg`; a
--| handler (`Fail.toResult`, `Fail.orElse`, ...) decides what failing means.
--| `Abort` is the same without the message.
--|
--|   import Std (Fail)
--|   import Std.Fail (ensure, need)
--|
--|   def turn (t: Text): {Fail} Int :=
--|     let (c, rest) := need t.uncons "expected a turn like L68, got '${t}'"
--|     ensure (c == 'L' || c == 'R') "expected L or R, got '${t}'"
--|     let n := rest.toIntOrFail
--|     if c == 'L' then -n else n
--|
--|   def parse (t: Text): Result Int Text := Fail.toResult (() => turn t)
-- (docs/proposals/errors.md)

--| Failing with a message: a computation that may stop with a reason, through
--| its one operation, `stop`. It returns `Empty`, so no handler can resume the
--| computation: there's no value to resume it with. Code calls
--| `Fail.fail msg`, which has any result type; handlers match on `stop`.
ability Fail where
  stop: Text → {Fail} Empty

--| Fails with `msg`, whatever result was expected.
def Fail.fail (msg: Text): {Fail} a := Empty.absurd (Fail.stop msg)

--| The value in an `Option`, or fail with `msg`.
def Fail.need (option: Option a) (msg: Text): {Fail} a := match option with
  | Some x => x
  | None => Fail.fail msg

--| The value in an `Option`, or fail with `msg`: `Fail.need` for dot notation,
--| `t.toNat.orFail "expected a number, got '${t}'"`.
def Option.orFail (option: Option a) (msg: Text): {Fail} a := Fail.need option msg

--| Fail with `msg` unless `ok`.
def Fail.ensure (ok: Bool) (msg: Text): {Fail} () := if ok then () else Fail.fail msg

--| Fail with `msg` unless `ok`, giving the lines after it the proof that `ok`
--| is `True`: a check that both stops the computation and proves a fact the
--| rest needs, such as a recursive call's decreasing measure. Bind the proof
--| by pattern, or read the box's `proof` field.
--|
--|   import Std (Fail)
--|
--|   def countdown (rounds: Nat): {Fail} Nat
--|       decreasing rounds
--|   :=
--|     let { proof = positive } := Fail.require (rounds != 0) "ran out"
--|     match rounds with
--|       | 1 => 0
--|       | _ => 1 + countdown (rounds - 1)
--|
--| It proves only the passing case: a failed check stops the computation, so
--| nothing after it runs, and there is no failure branch for a proof to reach.
--| Where no proof is needed, `Fail.ensure` (which only stops) is simpler.
def Fail.require (ok: Bool) (msg: Text): {Fail} ProofBox (ok = True) :=
  if h: ok = True then { proof = h } else Fail.fail msg

--| The value in a `Result`, or fail with its error: `Fail.toResult` undone.
def Result.orFail: (result: Result a Text) → {Fail} a
  | Ok x => x
  | Err m => Fail.fail m

-- Handlers. Other abilities pass through all of them, so `{IO, Fail}` code
-- works: what was printed before the failure stays printed.

--| `Ok` of the result, or `Err` of the message if the computation failed.
def Fail.toResult (prog: () → {Fail | e} a): {e} Result a Text :=
  handle prog() with
    | return x => Ok x
    | Fail.stop msg, k => Err msg

--| `Some` of the result, or `None` if the computation failed.
def Fail.toOption (prog: () → {Fail | e} a): {e} Option a :=
  handle prog() with
    | return x => Some x
    | Fail.stop msg, k => None

--| The result, or `fallback` if the computation failed.
def Fail.orElse (fallback: a) (prog: () → {Fail | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Fail.stop msg, k => fallback

--| The result, or `handler` of the message if the computation failed.
def Fail.recover (handler: Text → {e} a) (prog: () → {Fail | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Fail.stop msg, k => handler msg

--| Runs `prog` with `label: ` in front of its failure's message:
--| `Fail.context "line 3" (() => parseLine l)`. The `fail` in the clause
--| isn't caught by this handler: it goes to the next one out.
def Fail.context (label: Text) (prog: () → {Fail | e} a): {Fail | e} a :=
  handle prog() with
    | return x => x
    | Fail.stop msg, k => Fail.fail "${label}: ${msg}"

--| A test's outcome, as `stitchwort test` runs a test that may fail or give
--| up: `Ok` of its value, or `Err` of why it stopped. A
--| test written `test "…" := solvePart1 (parse example) == 290521` is
--| checked as `Fail.testOutcome (() => solvePart1 (parse example) == 290521)`,
--| and fails with the message if the parse fails. A failure's explanation
--| computes each side of the comparison the same way.
def Fail.testOutcome (body: () → {Abort, Fail | e} a): {e} Result a Text := Fail.toResult (() =>
  handle body() with
    | return x => x
    | Abort.stop u, k => Fail.fail "gave up (`Abort`)")

-- `Abort` and `Fail`, each as the other.

--| A computation that gave up fails with `msg`.
def Abort.orFail (msg: Text) (prog: () → {Abort | e} a): {Fail | e} a :=
  handle prog() with
    | return x => x
    | Abort.stop u, k => Fail.fail msg

--| A computation that failed gives up; its message is dropped.
def Fail.toAbort (prog: () → {Fail | e} a): {Abort | e} a :=
  handle prog() with
    | return x => x
    | Fail.stop msg, k => Abort.abort()

-- Reading numbers, with the same message everywhere (D1051). Spaces at
-- either end are allowed; the text is quoted as it was given.

--| `text` as a `Nat`, or fail with `expected a whole number, got 't'`.
def Text.toNatOrFail (text: Text): {Fail} Nat := Fail.need text.trim.toNat "expected a whole number, got '${text}'"

--| `text` as an `Int`, or fail with `expected a whole number, got 't'`.
def Text.toIntOrFail (text: Text): {Fail} Int := Fail.need text.trim.toInt "expected a whole number, got '${text}'"

-- Theorems. A handled computation computes, so each holds by `byComputing`, case
-- by case.

-- Specs: what every result of a call satisfies (`Effect.Always`), named
-- `fSpec` for the function `f` (`Option.orFailSpec`). A failing branch has
-- no result, so each spec is about the passing one.

--| Every value `Fail.need option msg` gives is the one in `option`.
theorem Fail.needSpec ∀ (option: Option a) (msg: Text): Effect.Always (x => option = Some x) (Fail.need option msg) :=
  match option with
    | Some x => byComputing
    | None => y => Empty.impossible y

--| Every value `option.orFail msg` gives is the one in `option`.
theorem Option.orFailSpec ∀ (option: Option a) (msg: Text): Effect.Always (x => option = Some x) (option.orFail msg) :=
  Fail.needSpec option msg

--| Every value `result.orFail` gives is the one in `result`'s `Ok`.
theorem Result.orFailSpec ∀ (result: Result a Text): Effect.Always (x => result = Ok x) result.orFail :=
  match result with
    | Ok x => byComputing
    | Err m => y => Empty.impossible y

--| After `Fail.ensure ok msg` finishes, `ok` is `True`.
theorem Fail.ensureSpec ∀ (ok: Bool) (msg: Text): Effect.Always (u => ok = True) (Fail.ensure ok msg) := match ok with
  | True => byComputing
  | False => y => Empty.impossible y

--| Every number `text.toNatOrFail` gives is what `text.trim.toNat` read.
theorem Text.toNatOrFailSpec ∀ (text: Text): Effect.Always (x => text.trim.toNat = Some x) text.toNatOrFail :=
  Fail.needSpec text.trim.toNat "expected a whole number, got '${text}'"

--| Every number `text.toIntOrFail` gives is what `text.trim.toInt` read.
theorem Text.toIntOrFailSpec ∀ (text: Text): Effect.Always (x => text.trim.toInt = Some x) text.toIntOrFail :=
  Fail.needSpec text.trim.toInt "expected a whole number, got '${text}'"

theorem Fail.toResultPure ∀ (v: a): Fail.toResult (() => v) = Ok v := byComputing

theorem Fail.toResultFail ∀ (msg: Text): Fail.toResult (() => (Fail.fail msg: a)) = Err msg := byComputing

--| `need` and `toResult` give `Option.toResult`.
theorem Fail.toResultNeed ∀ (msg: Text) (o: Option a): Fail.toResult (() => Fail.need o msg) = Option.toResult o msg :=
  match o with | None | Some _ => byComputing

theorem Fail.toResultEnsure ∀ (msg: Text) (ok: Bool):
    Fail.toResult (() => Fail.ensure ok msg) = (if ok then Ok () else Err msg) :=
  match ok with | True | False => byComputing

--| `orFail` and `toResult` undo each other.
theorem Fail.toResultOrFail ∀ (r: Result a Text): Fail.toResult (() => Result.orFail r) = r := match r with
  | Ok _ | Err _ => byComputing

--| Reading an `Option` and going on: the form a proof about a parser uses.
theorem Fail.toResultNeedThen ∀ (k: a → {Fail} b) (msg: Text) (o: Option a):
    Fail.toResult (() => k (Fail.need o msg)) = Option.fold o (Err msg) (x => Fail.toResult (() => k x)) :=
  match o with | None | Some _ => byComputing

theorem Fail.toOptionNeed ∀ (msg: Text) (o: Option a): Fail.toOption (() => Fail.need o msg) = o := match o with
  | None | Some _ => byComputing

theorem Abort.orFailNeed ∀ (msg: Text) (o: Option a):
    Fail.toResult (() => Abort.orFail msg (() => Abort.need o)) = Option.toResult o msg :=
  match o with | None | Some _ => byComputing

-- Laws about any computation. Each splits on what the computation does
-- first, with `match reify` (docs/proposals/proof-reification.md): in each
-- clause it has finished or failed, and the handlers compute.

--| Running `t`, then `k` on its result: fails as `t` does, or as `k` does.
theorem Fail.toResultThen ∀ (t: () → {Fail} a) (k: a → {Fail} b):
    Fail.toResult (() => k (t ())) = Result.flatMap (Fail.toResult t) (x => Fail.toResult (() => k x)) :=
  match reify t with
    | return x => byComputing
    | Fail.stop msg, _ => byComputing

--| A computation that can only fail is its result, failed again: it has
--| either finished or failed, and nothing else. So a proof about code that
--| calls a `{Fail}` helper, under whatever handlers, can `rewrite` the call
--| to its result and split on that, without going into the helper:
--| `rewrite Fail.isItsResult (() => parse line)`. [`Fail.toResultOrFail`]
--| is the other direction. Proof idea: split on what `t` does first; if it
--| failed, the two sides differ only in what follows the failure, which
--| takes an `Empty` and so is never reached.
theorem Fail.isItsResult ∀ (t: () → {Fail} a): t () = Result.orFail (Fail.toResult t) := match reify t with
  | return x => byComputing
  | Fail.stop msg, rest => Eq.cong (Effect.Comp.Call _) (Quot.funext _ _ _ _ (y => Empty.impossible y))

theorem Fail.toOptionThen ∀ (t: () → {Fail} a) (k: a → {Fail} b):
    Fail.toOption (() => k (t ())) = Option.flatMap (Fail.toOption t) (x => Fail.toOption (() => k x)) :=
  match reify t with
    | return x => byComputing
    | Fail.stop msg, _ => byComputing

--| `toOption` is `toResult` with the message dropped.
theorem Fail.toOptionToResult ∀ (t: () → {Fail} a): Fail.toOption t = Result.toOption (Fail.toResult t) :=
  match reify t with
    | return x => byComputing
    | Fail.stop msg, _ => byComputing

-- Reading a block that gave `Ok v`, one step at a time, as
-- `Abort.needEqSome` and the lemmas after it do for `Abort.toOption`: each
-- passes `use` what the block's first step gave and `toResult` of the rest.

--| A block starting with `need x msg` (or `x.orFail msg`) gave `Ok v`: `x` held a value.
theorem Fail.needEqOk ∀ [goal: Prop] [x: Option a] [msg: Text] [k: a → {Fail} b] [v: b]
    (h: Fail.toResult (() => k (Fail.need x msg)) = Ok v)
    (use: ∀ (u: a) => x = Some u → Fail.toResult (() => k u) = Ok v → goal):
    goal :=
  match e: x with | Some u => use u byComputing h

--| A block starting with `ensure ok msg` gave `Ok v`: `ok` held.
theorem Fail.ensureEqOk ∀ [goal: Prop] [ok: Bool] [msg: Text] [k: () → {Fail} b] [v: b]
    (h: Fail.toResult (() => k (Fail.ensure ok msg)) = Ok v)
    (use: ok = True → Fail.toResult (() => k ()) = Ok v → goal):
    goal :=
  match e: ok with | True => use byComputing h

--| A block starting with `r.orFail` gave `Ok v`: `r` was `Ok`.
theorem Fail.orFailEqOk ∀ [goal: Prop] [r: Result a Text] [k: a → {Fail} b] [v: b]
    (h: Fail.toResult (() => k (Result.orFail r)) = Ok v)
    (use: ∀ (u: a) => r = Ok u → Fail.toResult (() => k u) = Ok v → goal):
    goal :=
  match e: r with | Ok u => use u byComputing h

--| A block starting with any computation `t` gave `Ok v`: so did `t`. `t` is
--| found from `h`.
theorem Fail.thenEqOk ∀ [goal: Prop] [t: () → {Fail} a] [k: a → {Fail} b] [v: b]
    (h: Fail.toResult (() => k (t ())) = Ok v)
    (use: ∀ (u: a) => Fail.toResult t = Ok u → Fail.toResult (() => k u) = Ok v → goal):
    goal :=
  Result.flatMapEqOk (Fail.toResult t) (x => Fail.toResult (() => k x)) v (rewrite Fail.toResultThen t k at h) use

--| A map over a list fails with the first element's failure, or gives every
--| result.
-- By induction on the list; in the step, `Result.traverseCons` says what
-- `traverse` (a loop) does with the first element, then a split on `f x`: if
-- it finishes, `toResultThen` and the induction hypothesis say what the rest
-- gives.
theorem Fail.toResultMap ∀ (f: a → {Fail} b) (xs: List a):
    Fail.toResult (() => xs.map f) = Result.traverse xs (x => Fail.toResult (() => f x)) :=
  match xs with
    | [] => byComputing
    | [x, ..xs] =>
      rewrite Result.traverseCons (z => Fail.toResult (() => f z)) x xs then
        match reify (() => f x) with
          | return y => rewrite Fail.toResultThen (() => xs.map f) (ys => [y, ..ys]), Fail.toResultMap f xs
          | Fail.stop msg, _ => byComputing

--| A fold whose steps may fail: it fails as the first failing step does, or
--| folds every step's value. Proof idea: by induction on the list, as
--| [`Fail.toResultMap`] does, with the accumulator moved on by the first step.
theorem Fail.toResultFoldLeft ∀ (f: a → {Fail} b) (step: c → b → c) (xs: List a) (acc: c):
    Fail.toResult (() => List.foldLeft xs acc (acc x => step acc (f x)))
      = Result.map (Result.traverse xs (x => Fail.toResult (() => f x))) (ys => List.foldLeft ys acc step) :=
  match xs with
    | [] => byComputing
    | [x, ..rest] =>
      rewrite Result.traverseCons (z => Fail.toResult (() => f z)) x rest then
        match reify (() => f x) with
          | return y =>
            rewrite Fail.toResultFoldLeft f step rest (step acc y),
                Result.mapMap
                  (Cons y)
                  (ys => List.foldLeft ys acc step)
                  (Result.traverse rest (z => Fail.toResult (() => f z)))
          | Fail.stop msg, _ => byComputing

--| A sum of terms that may fail fails as the first failing term does, or is
--| the sum of every term's value.
theorem Fail.toResultSumBy ∀ (f: a → {Fail} Nat) (xs: List a):
    Fail.toResult (() => xs.sumBy f)
      = Result.map (Result.traverse xs (x => Fail.toResult (() => f x))) (ys => ys.sum) :=
  Fail.toResultFoldLeft f (acc y => acc + y) xs 0

--| A product of terms that may fail fails as the first failing term does, or
--| is the product of every term's value.
theorem Fail.toResultProductBy ∀ (f: a → {Fail} Nat) (xs: List a):
    Fail.toResult (() => xs.productBy f)
      = Result.map (Result.traverse xs (x => Fail.toResult (() => f x))) (ys => ys.product) :=
  Fail.toResultFoldLeft f (acc y => acc * y) xs 1

test "Fail: need Some" := Fail.toResult (() => Fail.need (Some 3) "none") == Ok 3
test "Fail: need None" := Fail.toResult (() => Fail.need (None: Option Nat) "none") == Err "none"
test "Fail: orFail" := Fail.toResult (() => Option.orFail (None: Option Nat) "none") == Err "none"
test "Fail: ensure" := Result.errorOrElse (Fail.toResult (() => Fail.ensure (1 > 2) "not bigger")) "" == "not bigger"
test "Fail: require" := Fail.toResult (() => (let { proof = _ } := Fail.require True "not true"; ())) == Ok ()
test "Fail: require false" :=
  Fail.toResult (() => (let { proof = _ } := Fail.require False "not true"; ())) == Err "not true"
test "Fail: toOption" := Fail.toOption (() => (Fail.fail "x": Nat)) == None
test "Fail: orElse" := Fail.orElse 0 (() => Fail.need (None: Option Nat) "none") == 0
test "Fail: recover" := Fail.recover (m => Text.length m) (() => Fail.fail "four") == 4
test "Fail: context" := Fail.toResult (() => Fail.context "line 3" (() => (Fail.fail "bad": Nat))) == Err "line 3: bad"
test "Fail: context, nested" :=
  Fail.toResult (() => Fail.context "file" (() => Fail.context "line 3" (() => (Fail.fail "bad": Nat))))
    == Err "file: line 3: bad"
test "Fail: context, no failure" := Fail.toResult (() => Fail.context "line 3" (() => 7)) == Ok 7
test "Fail: Result.orFail" := Fail.toResult (() => Result.orFail (Err "e": Result Nat Text)) == Err "e"
test "Fail: Abort.orFail" :=
  Fail.toResult (() => Abort.orFail "gave up" (() => Abort.need (None: Option Nat))) == Err "gave up"
test "Fail: toAbort" := Abort.toOption (() => Fail.toAbort (() => (Fail.fail "x": Nat))) == None
test "Fail: map" := Fail.toResult (() => List.map ["1", " 2 ", "3"] Text.toNatOrFail) == Ok [1, 2, 3]
test "Fail: map fails at the first bad element" :=
  Fail.toResult (() => List.map ["1", "x", "-3"] Text.toNatOrFail) == Err "expected a whole number, got 'x'"
test "Fail: forEach" := Fail.toResult (() => List.forEach [1, 2] (n => Fail.ensure (n < 3) "${n}")) == Ok ()
test "Fail: forEach fails at the first bad element" :=
  Fail.toResult (() => List.forEach [1, 5, 7] (n => Fail.ensure (n < 3) "${n}")) == Err "5"
test "Fail: toNatOrFail" := Fail.toResult (() => Text.toNatOrFail " 1x") == Err "expected a whole number, got ' 1x'"
test "Fail: toIntOrFail" := Fail.toResult (() => Text.toIntOrFail " -12 ") == Ok (-12)
