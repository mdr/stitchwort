--| `Fail.closing`: "close this afterwards", for code that fails with `Fail`.
--| It is in its own file because its tests log with `Emit`, which is built
--| on `Fail`.
-- (docs/proposals/scopes.md)

--| `body` with what `acquire` gives, then `release` of it, also when `body`
--| fails: "close this afterwards".
--|
--|   import Std (Emit, Fail)
--|
--|   def logged (name: Text): {Emit Text, Fail} Nat :=
--|     Fail.closing (() => Emit.emit "open ${name}") (opened => Emit.emit "close ${name}") (opened =>
--|       Emit.emit "write ${name}"
--|       7)
--|
--|   test "the ledger is closed" :=
--|     Emit.toListIn (() => Fail.toResult (() => logged "ledger"))
--|       == (["open ledger", "write ledger", "close ledger"], Ok 7)
--|
--| The order is `acquire`, `body`, `release`. If `body` fails, `release`
--| still runs and then the same failure goes on. If `release` fails, that
--| is the failure; if both fail, the message is the body's, then
--| `; then closing failed: `, then the release's. If `acquire` fails there
--| is nothing to release, and `release` doesn't run. Nested calls release
--| the inner one first.
--|
--| It sees a `Fail` and nothing else. `release` does **not** run when a
--| handler for another ability drops the body: a `Throw` of your own, an
--| `Abort`, a time limit. Turn those into `Fail` inside the body
--| (`Abort.orFail`, `Throw.orFail`), or handle them inside it. And `release` runs **twice**
--| if a handler outside this call resumes the body twice. A handler inside
--| `body` does neither harm. So this closes promptly on the ordinary paths;
--| it doesn't promise that nothing is left open
--| (docs/proposals/scopes.md).
def Fail.closing (acquire: () → {Fail | e} h) (release: h → {Fail | e} ()) (body: h → {Fail | e} a): {Fail | e} a :=
  let held := acquire ()
  match Fail.toResult (() => body held) with
    | Ok result =>
      release held
      result
    | Err why =>
      handle release held with
        | return _ => Fail.fail why
        | Fail.stop closeWhy, _ => Fail.fail "${why}; then closing failed: ${closeWhy}"

--| What [`Fail.closing`] gives once something is acquired, from the body's
--| outcome and the release's: the statement of [`Fail.toResultClosing`].
def Fail.closingOutcome: (body: Result a Text) → (release: Result () Text) → Result a Text
  | Ok result, Ok _ => Ok result
  | Ok _, Err closeWhy => Err closeWhy
  | Err why, Ok _ => Err why
  | Err why, Err closeWhy => Err "${why}; then closing failed: ${closeWhy}"

-- Laws, for code with no other ability: each splits on what the three
-- parts do, with `match reify`.

--| What `Fail.closing` gives, from what its three parts give: the body's
--| result if the release goes through, and otherwise the failure the doc of
--| [`Fail.closing`] names. The release's outcome is in every case with
--| something acquired, so the release has run in each. For code with no
--| other ability.
theorem Fail.toResultClosing ∀ (acquire: () → {Fail} h) (release: h → {Fail} ()) (body: h → {Fail} a):
    Fail.toResult (() => Fail.closing acquire release body)
      = Result.flatMap (Fail.toResult acquire) (held =>
        Fail.closingOutcome (Fail.toResult (() => body held)) (Fail.toResult (() => release held))) :=
  match reify acquire with
    | return held =>
      match reify (() => body held) with
        | return result =>
          match reify (() => release held) with
            | return _ => byComputing
            | Fail.stop closeWhy, _ => byComputing
        | Fail.stop why, _ =>
          match reify (() => release held) with
            | return _ => byComputing
            | Fail.stop closeWhy, _ => byComputing
    | Fail.stop msg, _ => byComputing

--| The body returned and the release went through: the body's result.
theorem Fail.closingReturned ∀ (acquire: () → {Fail} h) (release: h → {Fail} ()) (body: h → {Fail} a)
    (held: h) (result: a)
    (acquired: Fail.toResult acquire = Ok held)
    (returned: Fail.toResult (() => body held) = Ok result)
    (released: Fail.toResult (() => release held) = Ok ()):
    Fail.toResult (() => Fail.closing acquire release body) = Ok result :=
  rewrite Fail.toResultClosing acquire release body, acquired, returned, released

--| The body failed and the release went through: the same failure goes on.
theorem Fail.closingFailed ∀ (acquire: () → {Fail} h) (release: h → {Fail} ()) (body: h → {Fail} a)
    (held: h) (why: Text)
    (acquired: Fail.toResult acquire = Ok held)
    (failed: Fail.toResult (() => body held) = Err why)
    (released: Fail.toResult (() => release held) = Ok ()):
    Fail.toResult (() => Fail.closing acquire release body) = Err why :=
  rewrite Fail.toResultClosing acquire release body, acquired, failed, released

--| A release that says so, for the tests of `Fail.closing`.
def Fail.Tests.close (name: Text): {Emit Text} () := Emit.emit "close ${name}"

test "Fail.closing: body, then release, with the body's result" :=
  Emit.toListIn (() =>
    Fail.toResult (() =>
      Fail.closing (() => "ledger") Fail.Tests.close (name =>
        Emit.emit "write ${name}"
        7)))
    == (["write ledger", "close ledger"], Ok 7)
test "Fail.closing: the body fails, the release runs and the failure goes on" :=
  Emit.toListIn (() =>
    Fail.toResult (() =>
      Fail.closing (() => "ledger") Fail.Tests.close (name =>
        Emit.emit "write ${name}"
        (Fail.fail "no price": Nat))))
    == (["write ledger", "close ledger"], Err "no price")
test "Fail.closing: acquiring fails, nothing is released" :=
  Emit.toListIn (() =>
    Fail.toResult (() => Fail.closing (() => (Fail.fail "no such file": Text)) Fail.Tests.close (name => 7)))
    == ([], Err "no such file")
test "Fail.closing: nested, the inner one is released first" :=
  Emit.toListIn (() =>
    Fail.toResult (() =>
      Fail.closing (() => "ledger") Fail.Tests.close (ledger =>
        Fail.closing (() => "audit") Fail.Tests.close (audit => 7))))
    == (["close audit", "close ledger"], Ok 7)
test "Fail.closing: the release fails after the body returned" :=
  Fail.toResult (() => Fail.closing (() => "ledger") (name => Fail.fail "disk full") (name => 7)) == Err "disk full"
test "Fail.closing: both fail, both messages, and an outer release still runs" :=
  Emit.toListIn (() =>
    Fail.toResult (() =>
      Fail.closing (() => "ledger") Fail.Tests.close (ledger =>
        Fail.closing (() => "audit") (name => Fail.fail "disk full") (audit => (Fail.fail "no price": Nat)))))
    == (["close ledger"], Err "no price; then closing failed: disk full")
test "Fail.closing: a handler inside the body that drops it does no harm" :=
  Emit.toListIn (() =>
    Fail.toResult (() =>
      Fail.closing (() => "ledger") Fail.Tests.close (name => Abort.toOption (() => (Abort.abort(): Nat)))))
    == (["close ledger"], Ok None)
-- What it can't see: `Abort` handled outside drops the body, release and all.
test "Fail.closing: a handler for another ability outside drops the body, and nothing is released" :=
  Emit.toListIn (() =>
    Abort.toOption (() =>
      Fail.toResult (() => Fail.closing (() => "ledger") Fail.Tests.close (name => (Abort.abort(): Nat)))))
    == ([], None)

--| The example in [`Fail.closing`]'s doc.
def Fail.Tests.logged (name: Text): {Emit Text, Fail} Nat :=
  Fail.closing (() => Emit.emit "open ${name}") (opened => Emit.emit "close ${name}") (opened =>
    Emit.emit "write ${name}"
    7)

test "Fail.closing: the doc's example" :=
  Emit.toListIn (() => Fail.toResult (() => Fail.Tests.logged "ledger"))
    == (["open ledger", "write ledger", "close ledger"], Ok 7)
-- What it can't see, again: `Each` handled outside runs the rest of the body
-- once per element, and the release with it.
test "Fail.closing: a handler outside resumes the body twice, and it is released twice" :=
  Emit.toListIn (() =>
    Each.collectIn (() =>
      Fail.toResult (() => Fail.closing (() => "ledger") Fail.Tests.close (name => Each.each [1, 2]))))
    == (["close ledger", "close ledger"], [Ok 1, Ok 2])
