--| `Throw`: give up on a computation with an error of a type of your own, as
--| `Exception` does in Unison or a checked exception in Java. `Fail` is the
--| same with the error fixed as a message; `Abort` has no error at all. Code
--| that may refuse says which errors in its row, `{Throw QuoteError}`, and
--| stops with `Throw.throw error`; a handler (`Throw.toResult`,
--| `Throw.recover`, `Throw.orFail`, ...) decides what the error becomes.
--|
--|   import Std (Map, Throw)
--|
--|   type QuoteError = | TooHeavy (grams: Nat) | NoDelivery (postcode: Text)
--|
--|   def rates: Map Text Nat := [("IV27 4AA", 70)].toMap
--|
--|   def price (postcode: Text) (grams: Nat): {Throw QuoteError} Nat :=
--|     Throw.ensure (grams ≤ 30000) (TooHeavy grams)
--|     let rate := (rates.get postcode).orThrow (NoDelivery postcode)
--|     250 + rate * (grams / 100)
--|
--|   def priced (postcode: Text) (grams: Nat): Result Nat QuoteError :=
--|     Throw.toResult (() => price postcode grams)
--|
--| Use `Throw` for a refusal the caller is meant to tell apart and answer,
--| and `Fail` for what nobody planned for: a `match` on the error then says
--| every way the code refuses, and a new constructor without an arm doesn't
--| compile.
--|
--| With other abilities. Every handler here lets the other abilities in
--| the row through, so `{IO, Throw QuoteError}` code works, and what was
--| printed before the throw stays printed. `{Throw QuoteError, Fail}` is
--| two separate ways to stop: `Throw.toResult` answers the first and leaves
--| the `Fail`, `Fail.toResult` the reverse, in either order.
--|
--| At two types. A row has each ability once, so it can't hold `Throw` at
--| two error types: `{Throw QuoteError, Throw ApiError}` is `E-DUPLICATE`.
--| A layer that calls code throwing one type and itself throws another
--| converts at the call, `Throw.mapError QuoteError.toApi (() => price …)`,
--| and its own row says only its own type. For the same reason a row
--| variable can't stand for a row with `Throw` in it under a handler of
--| `Throw`: a wrapper that may throw the same error onwards says so,
--| `(prog: () → {Throw err | e} a): {Throw err | e} a` (`Throw.catch` is
--| one).
--|
--| "Close this afterwards": `Fail.closing` sees a `Fail` and not a
--| `Throw`. Inside its body, turn a throw into a failure with
--| `Throw.orFail`, or handle it there.
-- (docs/proposals/request-pipeline.md §1, docs/proposals/first-service.md)

--| Stopping with an error of type `err`, through its one operation, `raise`.
--| It returns `Empty`, so no handler can resume the computation: there's no
--| value to resume it with. Code calls `Throw.throw error`, which has any
--| result type; handlers match on `raise`.
ability Throw (err: Type) where
  raise: err → {Throw err} Empty

--| Stops with `error`, whatever result was expected.
def Throw.throw (error: err): {Throw err} a := Empty.absurd (Throw.raise error)

--| The value in an `Option`, or stop with `error`.
def Throw.need (option: Option a) (error: err): {Throw err} a := match option with
  | Some x => x
  | None => Throw.throw error

--| The value in an `Option`, or stop with `error`: `Throw.need` for dot
--| notation, `(rates.get postcode).orThrow (NoDelivery postcode)`.
def Option.orThrow (option: Option a) (error: err): {Throw err} a := Throw.need option error

--| Stop with `error` unless `ok`.
def Throw.ensure (ok: Bool) (error: err): {Throw err} () := if ok then () else Throw.throw error

--| The value in a `Result`, or stop with its error: `Throw.toResult` undone.
def Result.orThrow: (result: Result a err) → {Throw err} a
  | Ok x => x
  | Err error => Throw.throw error

-- Handlers. Other abilities pass through all of them.

--| `Ok` of the result, or `Err` of the error if the computation threw.
def Throw.toResult (prog: () → {Throw err | e} a): {e} Result a err :=
  handle prog() with
    | return x => Ok x
    | Throw.raise error, k => Err error

--| `Some` of the result, or `None` if the computation threw; the error is
--| dropped.
def Throw.toOption (prog: () → {Throw err | e} a): {e} Option a :=
  handle prog() with
    | return x => Some x
    | Throw.raise error, k => None

--| The result, or `fallback` if the computation threw.
def Throw.orElse (fallback: a) (prog: () → {Throw err | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Throw.raise error, k => fallback

--| The result, or `handler` of the error if the computation threw. The
--| handler can't throw the same type again; `Throw.catch` is for that.
def Throw.recover (handler: err → {e} a) (prog: () → {Throw err | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Throw.raise error, k => handler error

--| The result, or `handler` of the error if the computation threw, where
--| the handler may throw too: answer the errors you can and pass the rest
--| on.
--|
--|   Throw.catch (match | NoDelivery _ => 0 | other => Throw.throw other) (() => price postcode grams)
def Throw.catch (handler: err → {Throw err | e} a) (prog: () → {Throw err | e} a): {Throw err | e} a :=
  handle prog() with
    | return x => x
    | Throw.raise error, k => handler error

--| Runs a computation that has no error to throw: its `Throw` is of
--| `Empty`, which has no values. It takes the `Throw` out of the row where a
--| function has one for its callers' sake and this caller refuses nothing.
--| `Sql.transaction` is one, whose body may refuse. In a program that has
--| nobody to refuse, a worker say:
--|
--|     def claim (id: Nat): {Sql Shop, Fail} Option Job := Throw.never (() => Sql.transaction (() => …))
--|
--| Nothing is caught or lost, for a `prog` that does throw doesn't compile.
def Throw.never (prog: () → {Throw Empty | e} a): {e} a :=
  handle prog() with
    | return x => x
    | Throw.raise none, k => Empty.absurd none

--| Runs `prog` with its error changed by `f`: a layer giving the errors of
--| the layer under it its own type, `Throw.mapError QuoteError.toApi (() =>
--| price postcode grams)`.
def Throw.mapError (f: err → {e} other) (prog: () → {Throw err | e} a): {Throw other | e} a :=
  handle prog() with
    | return x => x
    | Throw.raise error, k => Throw.throw (f error)

-- `Throw` and `Fail`, each as the other.

--| A computation that threw fails, with `describe` of the error as the
--| message: for an error nothing above will answer, and inside
--| `Fail.closing`, which sees only `Fail`.
def Throw.orFail (describe: err → {e} Text) (prog: () → {Throw err | e} a): {Fail | e} a :=
  handle prog() with
    | return x => x
    | Throw.raise error, k => Fail.fail (describe error)

--| A computation that failed throws `wrap` of its message.
def Fail.orThrow (wrap: Text → {e} err) (prog: () → {Fail | e} a): {Throw err | e} a :=
  handle prog() with
    | return x => x
    | Fail.stop msg, k => Throw.throw (wrap msg)

-- Theorems. A handled computation computes, so the first group holds by
-- `byComputing`, case by case.

theorem Throw.toResultPure ∀ (v: a): (Throw.toResult (() => v): Result a err) = Ok v := byComputing

theorem Throw.toResultThrow ∀ (error: err): Throw.toResult (() => (Throw.throw error: a)) = Err error := byComputing

--| `orThrow` and `toResult` undo each other.
theorem Throw.toResultOrThrow ∀ (r: Result a err): Throw.toResult (() => Result.orThrow r) = r := match r with
  | Ok _ | Err _ => byComputing

--| `need` and `toResult` give `Option.toResult`.
theorem Throw.toResultNeed ∀ (error: err) (o: Option a):
    Throw.toResult (() => Throw.need o error) = Option.toResult o error :=
  match o with | None | Some _ => byComputing

--| What can't throw comes to a value, and that is what `never` gives.
theorem Throw.neverIs ∀ (t: () → {Throw Empty} a): Throw.toResult t = Ok (Throw.never t) := match reify t with
  | return x => byComputing
  | Throw.raise none, _ => Empty.impossible none

theorem Throw.toResultEnsure ∀ (error: err) (ok: Bool):
    Throw.toResult (() => Throw.ensure ok error) = (if ok then Ok () else Err error) :=
  match ok with | True | False => byComputing

-- Laws about any computation, each by a split on what it does first (`match
-- reify`): in each clause it has finished or thrown, and the handlers
-- compute.

--| Running `t`, then `k` on its result: throws as `t` does, or as `k` does.
theorem Throw.toResultThen ∀ (t: () → {Throw err} a) (k: a → {Throw err} b):
    Throw.toResult (() => k (t ())) = Result.flatMap (Throw.toResult t) (x => Throw.toResult (() => k x)) :=
  match reify t with
    | return x => byComputing
    | Throw.raise error, _ => byComputing

--| A computation that can only throw is its result, thrown again: it has
--| either finished or thrown, and nothing else. So a proof about code that
--| calls a `{Throw err}` helper, under whatever handlers, can `rewrite` the
--| call to its result and split on that, without going into the helper:
--| `rewrite Throw.isItsResult (() => authenticate request)`.
--| [`Throw.toResultOrThrow`] is the other direction. Proof idea: split on
--| what `t` does first; if it threw, the two sides differ only in what
--| follows the throw, which takes an `Empty` and so is never reached.
theorem Throw.isItsResult ∀ (t: () → {Throw err} a): t () = Result.orThrow (Throw.toResult t) := match reify t with
  | return x => byComputing
  | Throw.raise error, rest => Eq.cong (Effect.Comp.Call _) (Quot.funext _ _ _ _ (y => Empty.impossible y))

--| `toOption` is `toResult` with the error dropped.
theorem Throw.toOptionToResult ∀ (t: () → {Throw err} a): Throw.toOption t = Result.toOption (Throw.toResult t) :=
  match reify t with
    | return x => byComputing
    | Throw.raise error, _ => byComputing

--| `mapError` changes the error and nothing else.
theorem Throw.toResultMapError ∀ (f: err → other) (t: () → {Throw err} a):
    Throw.toResult (() => Throw.mapError f t) = Result.mapError (Throw.toResult t) f :=
  match reify t with
    | return x => byComputing
    | Throw.raise error, _ => byComputing

--| `orFail` fails exactly when the computation threw, with the error
--| described.
theorem Throw.toResultOrFail ∀ (describe: err → Text) (t: () → {Throw err} a):
    Fail.toResult (() => Throw.orFail describe t) = Result.mapError (Throw.toResult t) describe :=
  match reify t with
    | return x => byComputing
    | Throw.raise error, _ => byComputing

--| `Fail.orThrow` throws exactly when the computation failed, with the
--| message wrapped.
theorem Fail.toResultOrThrow ∀ (wrap: Text → err) (t: () → {Fail} a):
    Throw.toResult (() => Fail.orThrow wrap t) = Result.mapError (Fail.toResult t) wrap :=
  match reify t with
    | return x => byComputing
    | Fail.stop msg, _ => byComputing

--| A block starting with any computation `t` gave `Ok v`: so did `t`. `t` is
--| found from `h`, as with [`Fail.thenEqOk`].
theorem Throw.thenEqOk ∀ [goal: Prop] [t: () → {Throw err} a] [k: a → {Throw err} b] [v: b]
    (h: Throw.toResult (() => k (t ())) = Ok v)
    (use: ∀ (u: a) => Throw.toResult t = Ok u → Throw.toResult (() => k u) = Ok v → goal):
    goal :=
  Result.flatMapEqOk (Throw.toResult t) (x => Throw.toResult (() => k x)) v (rewrite Throw.toResultThen t k at h) use

type Throw.Tests.Refusal = | TooHeavy (grams: Nat) | NoDelivery (postcode: Text)

type Throw.Tests.Answer = { status: Nat, why: Text }

def Throw.Tests.price (postcode: Text) (grams: Nat): {Throw Throw.Tests.Refusal} Nat :=
  Throw.ensure (grams ≤ 30000) (Throw.Tests.Refusal.TooHeavy grams)
  let rate := (if postcode == "IV" then Some 7 else None).orThrow (Throw.Tests.Refusal.NoDelivery postcode)
  250 + rate * (grams / 100)

def Throw.Tests.Refusal.describe: (refusal: Throw.Tests.Refusal) → Text
  | Throw.Tests.Refusal.TooHeavy grams => "${grams} g is too heavy"
  | Throw.Tests.Refusal.NoDelivery postcode => "no delivery to ${postcode}"

def Throw.Tests.Refusal.toAnswer (refusal: Throw.Tests.Refusal): Throw.Tests.Answer :=
  { status = 422, why = refusal.describe }

--| Throws one type and fails: two separate ways to stop.
def Throw.Tests.both (grams: Text): {Throw Throw.Tests.Refusal, Fail} Nat := Throw.Tests.price "IV" grams.toNatOrFail

--| A layer over `price` with an error type of its own: the layer under
--| it is converted at the call.
def Throw.Tests.answered (postcode: Text) (grams: Nat): {Throw Throw.Tests.Answer} Nat :=
  Throw.ensure (postcode != "") ({ status = 400, why = "no postcode" }: Throw.Tests.Answer)
  Throw.mapError Throw.Tests.Refusal.toAnswer (() => Throw.Tests.price postcode grams)

test "Throw: toResult" := Throw.toResult (() => Throw.Tests.price "IV" 1000) == Ok 320
test "Throw: toResult, thrown" :=
  Throw.toResult (() => Throw.Tests.price "IV" 40000) == Err (Throw.Tests.Refusal.TooHeavy 40000)
test "Throw: orThrow" := Throw.toResult (() => Throw.Tests.price "ZZ" 10) == Err (Throw.Tests.Refusal.NoDelivery "ZZ")
test "Throw: toOption" := Throw.toOption (() => Throw.Tests.price "ZZ" 10) == None
test "Throw: orElse" := Throw.orElse 0 (() => Throw.Tests.price "ZZ" 10) == 0
test "Throw: recover" := Throw.recover (refusal => refusal.describe.length) (() => Throw.Tests.price "ZZ" 10) == 17
test "Throw: Result.orThrow" := Throw.toResult (() => Result.orThrow (Err 3: Result Text Nat)) == Err 3
test "Throw: catch answers one error and passes the rest on" :=
  [("ZZ", 10), ("IV", 40000)].map (ask =>
    Throw.toResult (() =>
      Throw.catch
        (match
          | Throw.Tests.Refusal.NoDelivery _ => 0
          | other => Throw.throw other)
        (() => Throw.Tests.price ask.fst ask.snd)))
    == [Ok 0, Err (Throw.Tests.Refusal.TooHeavy 40000)]
test "Throw: never, and what else the computation does goes through" :=
  Fail.toResult (() => Throw.never (() => 3)) == Ok 3
    ∧ Fail.toResult (() => Throw.never (() => (Fail.fail "no": Nat))) == Err "no"
test "Throw: mapError" :=
  Throw.toResult (() => Throw.mapError Throw.Tests.Refusal.toAnswer (() => Throw.Tests.price "ZZ" 10))
    == Err { status = 422, why = "no delivery to ZZ" }
test "Throw: orFail" :=
  Fail.toResult (() => Throw.orFail Throw.Tests.Refusal.describe (() => Throw.Tests.price "IV" 40000))
    == Err "40000 g is too heavy"
test "Throw: Fail.orThrow" := Throw.toResult (() => Fail.orThrow Text.length (() => (Fail.fail "four": Nat))) == Err 4
test "Throw with Fail: either handler first" :=
  (
    Fail.toResult (() => Throw.toResult (() => Throw.Tests.both "40000")),
    Throw.toResult (() => Fail.toResult (() => Throw.Tests.both "40000")),
    Fail.toResult (() => Throw.toResult (() => Throw.Tests.both "heavy")),
    Throw.toResult (() => Fail.toResult (() => Throw.Tests.both "heavy"))
  )
    == (
      Ok (Err (Throw.Tests.Refusal.TooHeavy 40000)),
      Err (Throw.Tests.Refusal.TooHeavy 40000),
      Err "expected a whole number, got 'heavy'",
      Ok (Err "expected a whole number, got 'heavy'")
    )
test "Throw at two types: the layer converts at the call" :=
  [("", 10), ("ZZ", 10), ("IV", 1000)].map (ask => Throw.toResult (() => Throw.Tests.answered ask.fst ask.snd))
    == [Err { status = 400, why = "no postcode" }, Err { status = 422, why = "no delivery to ZZ" }, Ok 320]
test "Throw inside Fail.closing: orFail lets the release run" :=
  Emit.toListIn (() =>
    Fail.toResult (() =>
      Fail.closing (() => Emit.emit "open") (opened => Emit.emit "close") (opened =>
        Throw.orFail Throw.Tests.Refusal.describe (() => Throw.Tests.price "ZZ" 10))))
    == (["open", "close"], Err "no delivery to ZZ")
