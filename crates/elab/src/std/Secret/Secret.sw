--| `Secret`: text that must not be shown, such as a password, a token or a
--| signing key. A `Secret` prints as `***`, alone or inside any record or
--| list that holds one, so it can't reach a log line, a failed test's
--| output or an error's message by being printed. It has no `==` and no
--| order, and no JSON form, so a record holding one has none of those
--| either until its author writes them. [`Secret.reveal`] is the one way
--| to read the text: search a program for `reveal` to find every place a
--| secret leaves its wrapper.
--|
--|   import Std (Env, Secret)
--|
--|   type Config = { port: Nat, proxySecret: Secret }
--|
--|   def config (): {Env} Option Config := (Secret.fromEnv "PROXY_SECRET").map (proxySecret => { port = 8080, proxySecret })
--|
--|   test "the secret is read and not shown" :=
--|     let read := Env.fixed [("PROXY_SECRET", "abc123")] config
--|     "${read}" == "Some { port = 8080, proxySecret = *** }" ∧ read.map (.proxySecret.reveal) == Some "abc123"
--|
--| `Secret` is abstract: outside `Std.Secret` its text can't be read by
--| `.value` or a pattern, only by `reveal`.
--|
--| **What it doesn't protect against.** A `Secret` is a habit the compiler
--| helps with, not a vault:
--|
--| - Text that `reveal` gave is ordinary text again, and prints.
--| - A password an author types as `Text` is not a secret; nothing notices.
--| - Comparing `secret.reveal == offered` stops at the first difference, so
--|   how long it takes says how much of a guess was right. Compare with
--|   `secret.same offered` ([`Secret.same`]).
--| - The text stays in memory until the runtime frees it, and is not wiped.
--| - Proofs and `byComputing` see a secret written in the source. Don't
--|   write one there: read it with [`Secret.fromEnv`].
-- (docs/proposals/service-words.md §3; service-crypto.md §1.2 for the comparison)

--| Text that is never shown.
abstract type Secret = new Text

--| The secret holding `text`.
def Secret.of (text: Text): Secret := Secret text

--| The secret's text: the one way to read it.
def Secret.reveal (secret: Secret): Text := secret.value

--| `***`, whatever the secret is.
instance Secret.instShow: Show Secret := Show.fromText (_ => "***")

--| The environment variable `name` as a secret, so that its value is never
--| plain text in the program, or `None` if it isn't set.
def Secret.fromEnv (name: Text): {Env} Option Secret := (Env.get name).map Secret.of

--| Whether the two hold the same text: `key.same (Secret.of offered)`. When
--| a program runs, the time it takes doesn't depend on where the two differ
--| ([`Crypto.sameBytes`], which says how far that goes). It does depend on
--| their lengths, and two of different lengths answer at once: it can give
--| away how long the secret is, in UTF-8 bytes, and nothing else about it.
def Secret.same (secret offered: Secret): Bool := Crypto.sameBytes secret.reveal.utf8 offered.reveal.utf8

--| What went in comes out.
theorem Secret.revealOf ∀ (text: Text): (Secret.of text).reveal = text := byComputing

theorem Secret.ofReveal ∀ (secret: Secret): Secret.of secret.reveal = secret := match secret with
  | Secret _ => byComputing

--| [`Secret.same`] says yes for one secret and itself, and for no two others.
theorem Secret.sameIff ∀ (a b: Secret): a.same b = True ↔ a = b := {
  forward = same =>
    let texts: a.reveal = b.reveal :=
      Option.someInjective
        (calc Some a.reveal
          _ = a.reveal.utf8.toText := (Bytes.utf8RoundTrip a.reveal).flipped
          _ = b.reveal.utf8.toText := Eq.cong Bytes.toText (DecEq.sound same)
          _ = Some b.reveal := Bytes.utf8RoundTrip b.reveal)
    calc a
      _ = Secret.of a.reveal := (Secret.ofReveal a).flipped
      _ = Secret.of b.reveal := Eq.cong Secret.of texts
      _ = b := Secret.ofReveal b,
  backward = is => rewrite is then DecEq.refl b.reveal.utf8
}

type Secret.Tests.Config = { port: Nat, proxySecret: Secret }

test "Secret: prints as the mask, alone and inside a record, an option and a list" :=
  let secret := Secret.of "hunter2"
  ("${secret}", "${({ port = 8080, proxySecret = secret }: Secret.Tests.Config)}", "${[Some secret]}")
    == ("***", "{ port = 8080, proxySecret = *** }", "[Some ***]")

test "Secret: reveal reads it" := (Secret.of "hunter2").reveal == "hunter2"

test "Secret.same: the same text, and nothing shorter, longer or different" :=
  let same := (offered: Text) => (Secret.of "ключ").same (Secret.of offered)
  (same "ключ", ["", "клю", "ключи", "Ключ"].any same, (Secret.of "").same (Secret.of "")) == (True, False, True)

test "Secret: from the environment" :=
  Env.fixed [("TOKEN", "abc123")] (() => ((Secret.fromEnv "TOKEN").map .reveal, (Secret.fromEnv "OTHER").map .reveal))
    == (Some "abc123", None)
