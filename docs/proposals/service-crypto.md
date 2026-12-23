# Cryptography for a service: what we write, what we borrow, what we leave outside (SW-7673)

**Status:** a proposal, 23 Dec 2026. Nothing here is decided or built. The
samples in [service-crypto/](service-crypto/) check and run on tonight's
`main`. Claims are marked **[run]** (I ran it), **[web]** (read in a source,
linked) or **[guess]**.

## The first page

**The problem.** A service has to know who is calling, keep its secrets out
of its logs, sign in to its database and talk over encrypted connections.
Each of those rests on cryptography, and cryptography fails in two ways
that look nothing alike. The arithmetic can be wrong or leak (through how
long it takes), which no type system of ours can see. Or the arithmetic is
right and the code around it is wrong: it lets the token choose its own
algorithm, forgets the expiry, logs the key. Most of the published breaks
of token checking are of the second kind **[web]** (RFC 8725 §2), and that
kind is exactly what types are good at.

**The change.** Split every piece along that line.

- *The arithmetic comes from a vetted library on the host* (hashing, the
  keyed hash, comparing, password stretching, signature checks, random
  bytes), as about eight small operations. The hashes are ordinary std
  functions with a Stitchwort definition, which the runtime replaces with
  the library's code, the way `Text` is a list to a proof and a buffer when
  run. So a proof and a test see the definition, and a service runs the
  library.
- *The rules around it are written in Stitchwort* (reading a token, which
  algorithm, expiry, audience, the database's sign-in exchange, webhook
  formats), with types that make the known mistakes not compile.
- *TLS is not ours at all.* The listener's stays with the proxy in front
  (as [request-pipeline.md](request-pipeline.md) already recommends);
  outgoing connections get it from the host's TLS library inside the
  connection, when outgoing connections are built.
- *Passwords are not held by a service* in the first version.

**What it should do.** A service author writes `signedIn key request
service` and gets a caller the service can rely on; seven of the nine mistakes in
§1.1's table are compile errors or have no function to make them with. The
trusted code we add is thin wrappers over a library other people audit.
What we cannot promise, we say: **Stitchwort makes no promise about how
long any code takes, so no Stitchwort code may be the thing that keeps a
secret from leaking through timing.** That is the whole reason the
arithmetic is on the host; speed (below) is the second reason.

**What I tried [run].** SHA-256 and HMAC written as pure Stitchwort
definitions from the standard, about 130 lines, pass the official test
vectors first time, on the native runner, the bytecode machine and
JavaScript. A JWT check over that HMAC accepts a token signed by other
software and refuses a changed payload, a wrong key, an expired token,
`alg: none` and `alg: RS256` over an HMAC. The database sign-in arithmetic
(SCRAM-SHA-256) reproduces the RFC's example exchange. A made-up caller
and a peek at a secret are both `E-ABSTRACT`. And it is slow: 100,000 bytes
hash in 1.4 s against 0.05 ms for the host's library, about 29,000 times
slower; the database sign-in's 4,096 rounds take 14 s against 0.5 ms.

| Piece | Where it lives | Why |
|---|---|---|
| TLS, incoming | The proxy in front | The largest and riskiest piece; the proxy is there anyway. Lean's HTTP server does the same **[web]** |
| TLS, outgoing (HTTP client, Postgres) | Host library, inside the connection | Can't be left out and must not be written by us. Built with outgoing connections, not before |
| Comparing a secret | Host | Constant time can't be promised by our compiler |
| SHA-256, HMAC-SHA-256, PBKDF2 | Host, with a Stitchwort definition beside each | 29,000× faster **[run]**; keys stay out of code whose timing we don't control; the definition is what tests and proofs use |
| Checking a token (JWT) | Stitchwort, over the host's keyed-hash and signature checks | The famous failures are in the rules, and types remove them |
| Signature checks with public keys (EdDSA, ES256, RS256) | Host | Curve and big-number arithmetic: thousands of lines we would have to trust ourselves on |
| Passwords | Nowhere: sign-in is by token from an identity provider | A service that holds no passwords can't leak them. Argon2 on the host if that changes |
| Random identifiers | Host (the operating system's generator), behind an ability | Std's `Random` is replayable from a seed by design, which is the opposite of what a session id needs |
| Postgres sign-in (SCRAM-SHA-256) | Stitchwort for the exchange, host for the hashing | The exchange is text and four formulas; the hashing is 4,096 rounds |
| Webhook signatures | Stitchwort, over the host's keyed hash | Formats differ by sender; the check is ten lines once HMAC and the clock exist |

**Size.** Seven stages, about 16 to 29 agent hours in all **[guess]**, of
which the first (hashes, comparing, `Secret`) is 2 to 4 and unblocks the
rest. §7 has the stages and their stop rules.

**Questions for Matt** (§8, five): whether the first service checks tokens
itself or stays behind the proxy; whether a service ever holds passwords;
that outgoing TLS is host code, an exception to "protocols in Stitchwort"
(D4174); how test keys are kept out of production (a new `@[testOnly]`
mark, or a run-time flag); and which library is trusted.

## 1. What a service needs, piece by piece

For each: what it is for, how it goes wrong, where it lives.

### 1.1 Checking a signed token

A JWT is three base64url pieces, `header.payload.signature`; the signature
is over the first two as sent (RFC 7515 §5.1 **[web]**). With HMAC (HS256)
the checker holds the same key as the issuer. With public keys (EdDSA,
ES256, RS256) it holds only the public half, which is why a service that
only checks tokens should prefer them: nothing it holds can forge one.

How it goes wrong, from RFC 8725 **[web]**
(<https://www.rfc-editor.org/rfc/rfc8725.txt>):

| Mistake | RFC 8725 | What stops it here |
|---|---|---|
| The token says `alg: none` and the library believes it | §2.1, §3.1 | The key's type is its algorithm. No key type means "none" **[run]** |
| Algorithm confusion: the service expects RS256, the attacker sends HS256 signed with the *public* key as the HMAC key | §2.1, §3.1 | The check never reads `alg` to choose; there is no function from a public key to an `HmacKey` **[run]** for the first half |
| A short HMAC key, guessed offline | §2.2, §3.5 | `HmacKey.fromSecret` gives `None` under 32 bytes **[run]** |
| No expiry checked | RFC 7519 §4.1.4 | The check needs `Clock` in its row and refuses a token with no `exp` **[run]** |
| Audience or issuer not checked: a token for another service is accepted | §2.7, §3.8, §3.9 | `expect` is a required argument with both; there is no default |
| `kid`, `jku`, `x5u` in the header used to look up or fetch a key | §2.9, §3.10 | Keys are a fixed list given at start-up. No function fetches one named by a token |
| Claims read before the signature passes | | The payload is only decoded after the comparison **[run]**; the result type is `Verified` |
| Two spellings of one JSON (a repeated field) read differently by two parsers | §2.6 | *Not the types.* The JSON reader must refuse a repeated field name: a requirement on the JSON library |
| One kind of token accepted as another | §2.8, §3.11 | Optional `typ` in `expect`; otherwise not the types |

Where: the rules in Stitchwort; `hmacVerify` and the public-key `verify`
on the host.

### 1.2 Comparing secrets

An ordinary comparison stops at the first byte that differs, so its time
says how many leading bytes were right. Over a network that is measurable
with enough tries: 15 to 100 µs resolution across the internet and 100 ns
on a local network **[web]** (Crosby, Wallach and Riedi 2009,
<https://www.cs.rice.edu/~dwallach/pub/crosby-timing2009.pdf>). Every
language has a special function for this (§3).

Where: the host. The sample's `sameBytes` reads every byte and folds the
differences together, which is the right *shape* and nothing more. See §2.

### 1.3 Passwords

A password store must be slow and memory-hungry on purpose, so a stolen
table is expensive to guess through. OWASP's current minimum is Argon2id
with 19 MiB and 2 passes, or PBKDF2-HMAC-SHA256 with 600,000 rounds
**[web]**
(<https://cheatsheetseries.owasp.org/cheatsheets/Password_Storage_Cheat_Sheet.html>;
Argon2 is RFC 9106). The defender pays that cost on every sign-in and the
attacker pays it per guess in tuned native code, so a slow implementation
loses twice: at 29,000× slower **[run]**, a Stitchwort PBKDF2 could afford
about 20 rounds in the time the host does 600,000 (my inference from those
two figures, not a source's).

Whether a service should hold passwords at all: no, if it can avoid it. An
identity provider signs tokens and the service checks them (§1.1); the
password table, its resets and its breach are someone else's speciality.

Where: nowhere in the first version. If Matt says a service must (§8 Q2),
`Password.hash` and `Password.verify` are two host operations over Argon2id
with the parameters fixed in std, and never Stitchwort.

### 1.4 Random identifiers

Session ids, request ids, the nonce in the database sign-in. A session id
needs the operating system's generator and at least 64 bits of entropy,
128 where we make our own **[web]** (OWASP Session Management Cheat Sheet).
A UUID is not a secret: RFC 9562 §8 says UUIDs "MUST NOT be used as
security capabilities"; version 4 has 122 random bits and version 7 has 74
after a timestamp **[web]** (<https://www.rfc-editor.org/rfc/rfc9562.txt>).

How it goes wrong: a seeded generator used for a secret. Std's `Random` is
"replayable from its seed" by design **[run]** (its doc comment).

Where: one host operation, `Entropy.bytes`, behind an ability of its own,
so a function that makes secrets says `{Entropy}` and can't be given
`Random`.

### 1.5 Postgres sign-in (SCRAM-SHA-256)

RFC 5802 and RFC 7677. The client proves it knows the password without
sending it, and the server proves it holds the verifier **[web]**:

```
SaltedPassword  := Hi(password, salt, i)          -- PBKDF2, HMAC-SHA-256, one block
ClientKey       := HMAC(SaltedPassword, "Client Key")
StoredKey       := H(ClientKey)
ClientSignature := HMAC(StoredKey, AuthMessage)
ClientProof     := ClientKey XOR ClientSignature
ServerSignature := HMAC(HMAC(SaltedPassword, "Server Key"), AuthMessage)
```

Postgres's default is 4,096 rounds (`scram_iterations`) **[web]**
(<https://www.postgresql.org/docs/current/runtime-config-connection.html>;
the exchange is at
<https://www.postgresql.org/docs/current/sasl-authentication.html>).

How it goes wrong: the client skips checking `ServerSignature` (then
anyone can pretend to be the database); the nonce is not random or not
checked to start with the client's; the server names a huge round count
and the client obeys; the legacy MD5 method is accepted instead.

Where: the exchange in Stitchwort, PBKDF2 and HMAC on the host. §6 lists
the functions for SW-7671.

### 1.6 TLS

Incoming: the proxy. Outgoing: the host's TLS library wraps the connection
before any Stitchwort protocol code sees a byte, with certificates checked
against the system's or a bundled root list and no switch to turn that
off. Writing TLS in Stitchwort is not on the table: it is tens of
thousands of lines of the arithmetic we just declined to write, plus a
state machine with a long history of breaks. Haskell and OCaml did write
their own (§3), over C primitives and over years.

How it goes wrong (in applications, not in the library): certificate
checking switched off "for testing"; the host name not checked; an old
protocol version allowed. All three are options we simply don't offer.

### 1.7 Webhook signatures

The sender signs the body with a shared key and the receiver recomputes.
Stripe signs `timestamp.body` with HMAC-SHA256, sends `t=…,v1=…`, may send
several `v1` during key rotation, and its libraries allow 5 minutes of age
**[web]** (<https://docs.stripe.com/webhooks>). GitHub sends
`X-Hub-Signature-256: sha256=<hex>` over the body **[web]**
(<https://docs.github.com/en/webhooks/using-webhooks/validating-webhook-deliveries>).

How it goes wrong: the signature is checked over the JSON after parsing and
printing it again, not the bytes received; the timestamp is ignored, so an
old delivery can be replayed; `==` is used to compare.

Where: Stitchwort. The types help with the first: `Webhook.check` takes the
raw body and returns `Verified Bytes`, and the decoder for a webhook's JSON
takes a `Verified Bytes`, so what was checked is what is read. That needs
the request to keep its raw body ([http.md](http.md)'s `Bytes`).

## 2. What can be proved, and what can't

**Constant time: no, and not close.** The compiler promises results, not
durations. A `Nat` has no fixed width, so arithmetic takes longer on larger
numbers; `==` on lists stops early; a `match` is a branch; values are
allocated and counted; the optimiser is free to turn a careful fold back
into an early exit; and there are three runners with three different
timings (the same 100,000-byte hash takes 1.5 s native, 4.3 s as
JavaScript, 23 s on the machine **[run]**). Projects that set out to
promise this needed a purpose-built language and compiler: HACL\* proves
"secret independence" for its sources **[web]**
(<https://github.com/hacl-star/hacl-star>), and even carefully written C
loses the property to ordinary compilers, as a 2025 study of 44,604 builds
found **[web]** (Schneider et al., "Breaking Bad",
<https://arxiv.org/abs/2410.13489>). Rust's `subtle` calls itself a "best
effort" for the same reason **[web]**. So the rule is simple: *a secret's
bytes are only ever handed whole to a host operation.* Stitchwort code may
carry a secret around; it never computes on one.

That rule has a welcome consequence. Everything else a token check does is
on the attacker's own data (splitting, base64, JSON, the claims), where
timing tells them nothing they didn't send.

**"This is SHA-256": what stating it gives.** There is no simpler
description of SHA-256 than its algorithm, so a Stitchwort definition
transcribed from FIPS 180-4 is as good a statement as exists. What we get:

- The test vectors as tests **[run]**, and as theorems: `sha256OfAbc` in
  [Proved.sw](service-crypto/src/Crypto/Proved.sw) is checked by the kernel
  computing the digest itself, in 27 s for a one-block message **[run]**.
  Affordable for a handful, not for a suite.
- Something to test the host's version against, on every runner, with
  random inputs: the trusted native code has a definition it must agree
  with. That agreement is tested, not proved.
- Proofs about code that *uses* the hash can speak of it.

What it doesn't give: that SHA-256 is hard to invert or collide (nobody can
prove that; it is an assumption every user of it makes), and anything about
timing.

**What is worth proving [guess].**

| Statement | Size | Worth it? |
|---|---|---|
| `Token.check key token = Ok v` only if the HMAC of the first two pieces under `key` equals the third, the header's `alg` is the key's, and `now < v.expires` | 100 to 200 lines | Yes: it is "no token without a valid signature is ever accepted", for all inputs, and it is the statement that the algorithm can't be chosen by the token |
| base64url: decoding what was encoded gives it back, and only one text decodes to a given signature | 50 to 100 lines | Yes: the second half is why the sample refuses stray low bits |
| SCRAM: a proof made by `clientProof` passes the server's check against `StoredKey` | 30 to 60 lines, on std's `Nat.xor` lemmas | Cheap; catches a transcription slip |
| The pure SHA-256 equals the host's | not possible | Tested instead |
| Constant time, good randomness, anything about TLS | not possible | Trusted |

## 3. What other languages do

All **[web]**, read on 23 Dec 2026.

| Language | Hashes and comparing | TLS | Token checking |
|---|---|---|---|
| Haskell | `crypton` (the maintained fork of `cryptonite`): C and assembly behind bindings. `constEq` in `memory`: "A constant time equality test", which gives up early on different lengths (<https://hackage.haskell.org/package/crypton>, <https://hackage.haskell.org/package/memory/docs/Data-ByteArray.html>) | `tls`: "Native Haskell TLS 1.2/1.3", over crypton (<https://hackage.haskell.org/package/tls>) | `jose`: every algorithm but `none` is accepted unless the caller narrows it; the caller must give an audience check (<https://hackage-content.haskell.org/package/jose-0.13/docs/Crypto-JWT.html>) |
| OCaml | `mirage-crypto`: "allocation-free and loop-free C code"; curves "with primitives taken from Fiat", code generated from Coq proofs; `eqaf` for comparing, which calls itself "fragile" (<https://github.com/mirage/mirage-crypto>, <https://ocaml.org/p/mirage-crypto-ec/latest>, <https://github.com/mirage/eqaf>) | `tls`: "purely in OCaml", over mirage-crypto (<https://github.com/mirleft/ocaml-tls>) | not looked at |
| Lean 4 | Nothing found in the core library; third-party packages and bindings to C. Microsoft verifies *Rust* cryptography in Lean through Aeneas: functional correctness, no timing claim (<https://www.microsoft.com/en-us/research/blog/verifying-rust-cryptography-in-symcrypt-from-standards-to-code/>) | "We do not plan to add TLS support to the Lean HTTP server"; use a reverse proxy (<https://leanprover-community.github.io/archive/stream/270676-lean4/topic/Plan.20with.20Http.20and.20Https.html>) | none found |
| Unison | Builtins implemented in the Haskell runtime over crypton: hashes, HMAC, Ed25519, P-256 and RSA checks, Argon2, random bytes (<https://raw.githubusercontent.com/unisonweb/unison/trunk/unison-runtime/src/Unison/Runtime/Foreign/Function.hs>) | Builtins over Haskell's `tls`, same file | not looked at |
| Go | Standard library. `subtle.ConstantTimeCompare`: time "independent of the contents", returns at once on different lengths; `hmac.Equal` (<https://pkg.go.dev/crypto/subtle>, <https://pkg.go.dev/crypto/hmac>) | Standard library `crypto/tls` (not re-read for this note) | outside the standard library |
| Rust (our host) | `sha2`, `hmac`, `subtle` (pure Rust), or `aws-lc-rs` (C and assembly) | `rustls`, on `aws-lc-rs` by default (<https://docs.rs/rustls/latest/rustls/>) | `jsonwebtoken`: the caller states the algorithms; `exp` required by default (<https://docs.rs/jsonwebtoken/latest/jsonwebtoken/struct.Validation.html>) |

Three things to take from it. Nobody writes the primitives in the
functional language itself: Haskell, OCaml and Unison all sit on C.
Unison's shape is the one proposed here: a short list of builtins in the
runtime's language. And no library in the table makes algorithm confusion a
type error; they make it a setting, which is the gap our types fill.

## 4. What a service author sees

Proposed std, namespace `Std.Crypto`. The first three blocks run today in
the sample, over the pure hash **[run]**; the rest is design.

```
-- Secrets
abstract type Secret                                   -- prints ***; no ==, no ordering, no JSON
Secret.sameAs: Secret → Bytes → Bool                   -- host comparison
Settings.secret: Text → {Settings} Secret              -- the one way to get one in production

-- Keys: the type is the algorithm
abstract type HmacKey
HmacKey.fromSecret: Secret → Option HmacKey            -- None under 32 bytes
type PublicKey = | Ed25519 (key: …) | P256 (key: …) | Rsa (key: …)
PublicKey.fromPem: Text → Option PublicKey             -- public, so plain Text
type TokenKey = | Shared (key: HmacKey) | Public (key: PublicKey)

-- Checked values
abstract type Verified (a: Type)                       -- built only by a check
Verified.claims: Verified a → a

type Expect = { issuer: Text, audience: Text, leeway: Seconds }
Token.check [Claims c]: Expect → NonEmptyList TokenKey → Text → {Clock} Result (Verified c) TokenError
Webhook.check: Sender → HmacKey → Headers → Bytes → {Clock} Result (Verified Bytes) WebhookError

-- Who is calling
ability Caller where
  who: () → {Caller} Verified Identity

-- Random
ability Entropy where
  bytes: Nat → {Entropy} Bytes
SessionId.fresh: () → {Entropy} SessionId              -- 128 bits; prints ***
```

- **A `Secret` doesn't print** and can't be read back: `"${secret}"` is
  `***`, alone or in a list or record, and `secret.value` outside its home
  is `E-ABSTRACT` **[run]**
  ([Peek.sw](service-crypto/reject/Service/Peek.sw)). This closes the
  second gap request-pipeline.md §4 listed (a `new` type's value was
  public): `abstract type` does it today. It has no `@[json]` mark, so
  under D4170 a record holding one doesn't convert to JSON and can't reach
  a log field. The first gap stays: a password typed as plain `Text` still
  prints. `Secret` is something an author chooses.
- **A key's algorithm is its type.** `Token.check` never asks the token
  which algorithm to use. It computes the check its key calls for, then
  refuses a header that names another, by name, so the refusal is readable
  in a log **[run]**: `wrong algorithm 'RS256'`. A misconfiguration the
  types can't see remains: someone puts the public key's text in the
  setting meant for the shared key. `HmacKey.fromSecret` can refuse text
  that starts `-----BEGIN` as a cheap guard.
- **A verified caller can't be made up.** `Caller.who` answers with a
  `Verified Identity`. A handler of `Caller` has to resume with one, and
  outside std only a check makes one: writing `{ value = { subject =
  "root", … } }` is `E-ABSTRACT` **[run]**
  ([Forge.sw](service-crypto/reject/Service/Forge.sw)). There is
  deliberately no `Verified.map`: it would turn any verified thing into any
  claim. This strengthens request-pipeline.md §3, where "the only handler
  is `signedIn`" was a convention. The proxy sign-in of that paper fits the
  same type: `Proxy.check: Secret → Headers → Result (Verified Identity) …`.
- **Expiry needs the clock**, so the check has `{Clock}` in its row (the
  ability SW-7670 is building) and a test fixes the time: `Clock.fixed
  (Instant 1999) (() => Token.check key token)` **[run]**. A token with no
  `exp` is refused; `leeway` in `Expect` is the allowance for clocks that
  disagree (RFC 7519 §4.1.4 suggests "no more than a few minutes"
  **[web]**).
- **Most tests need no key at all.** Because `Caller` is an ability, a test
  of a service handles it directly. Only tests of sign-in itself need a
  key.
- **Test keys and production.** A test of sign-in needs `HmacKey.forTest
  "…"`, a key written in the source, and a test of a service needs
  `Verified.forTest identity`. Both are forgeries by design, and both must
  not be reachable from `main`. Two ways (§8 Q4): a mark, `@[testOnly]`,
  that the compiler enforces (a marked name may be used only in a `test`
  or in another marked definition); or a flag inside the value that the
  listener checks before it opens its port, which the sample does **[run]**:
  `refusing to start: the signing key is a test key`. The flag works for a
  key, which exists at start-up, and poorly for a `Verified`, which is made
  per request.

## 5. The trusted code

What becomes trusted, all of it on the host:

| Operation | Kind | Definition in Stitchwort? |
|---|---|---|
| `sha256: Bytes → Bytes` | pure function, replaced at run time | Yes (the sample) |
| `hmacSha256: Bytes → Bytes → Bytes` | same | Yes (the sample) |
| `pbkdf2HmacSha256: Bytes → Bytes → Nat → Bytes` | same | Yes (the sample's `saltedPassword`) |
| `sameBytes: Bytes → Bytes → Bool` | same | Yes: `a == b`. The host adds the property we can't state |
| `hmacVerify: HmacKey → Bytes → Bytes → Bool` | same | Yes: `hmacSha256 key message == tag` |
| `verifySignature: PublicKey → Bytes → Bytes → Bool` | pure, opaque | No: a definition would be the curve arithmetic. Tested on the RFCs' and Wycheproof's vectors |
| `Entropy.bytes` | host operation (`IO.host`) | No; a counting fake for tests |
| TLS on an outgoing connection | inside the connection's host operation | No |
| (`argon2id`, only if Q2 says so) | pure, opaque | No |

Each operation with a definition gets a test that the two agree on every
runner (native, the machine, JavaScript), on the standards' vectors and on
random inputs, as the lanes' common rules now require of any trusted
piece. For JavaScript, Node's `crypto` is synchronous; in the browser the
platform's hashing is asynchronous, so the playground would run the
compiled definition, which is fine for a page that serves nobody
**[guess]**.

**Which library [web].** `aws-lc-rs` is what `rustls` uses by default, so
it arrives with outgoing TLS anyway; parts of the underlying AWS-LC are
machine-verified for correctness (SHA-384/512, AES-GCM, the curve
assembly), though SHA-256 and HMAC-SHA-256 are not on that list and none
of it claims constant time (<https://github.com/aws/aws-lc>). It needs a C
toolchain to build. RustCrypto's `sha2`, `hmac` and `subtle` are pure
Rust, build anywhere including for the browser, and I found no audit
notes on their pages. `ring` calls itself "an experiment" and rustls has
deprecated it as the default. `rustls` itself had one independent audit,
in 2020 (Cure53, <https://cure53.de/pentest-report_rustls.pdf>; I read a
summary, not the report).

## 6. SCRAM for the Postgres paper (SW-7671)

The functions a Postgres client would call. The arithmetic runs today in
[Scram.sw](service-crypto/src/Crypto/Scram.sw) against RFC 7677's example
**[run]**; the message types are design.

| Function | Does |
|---|---|
| `Scram.Nonce.fresh: () → {Entropy} Nonce` | 18 random bytes, base64 |
| `Scram.clientFirst: Nonce → ClientFirst` | The text `n,,n=,r=<nonce>` for `SASLInitialResponse` (Postgres ignores the user name here **[web]**) and the state for the next step |
| `Scram.readServerFirst: ClientFirst → Text → Result ServerFirst ScramError` | Reads `r=…,s=…,i=…`; refuses a nonce that doesn't start with ours, and rounds under 4,096 or over a ceiling (say 1,000,000) |
| `Scram.saltedPassword: Secret → Bytes → Nat → SaltedPassword` | The slow step, on the host. The result is itself secret (abstract, prints `***`) and can be kept for the pool's later connections to the same salt and rounds |
| `Scram.clientFinal: ServerFirst → SaltedPassword → ClientFinal` | The text `c=biws,r=…,p=<proof>` for `SASLResponse`, and the server signature to expect |
| `Scram.checkServerFinal: ClientFinal → Text → Result () ScramError` | Reads `v=…` from `AuthenticationSASLFinal` and compares. Not optional: each step takes the previous step's state, so a client can't reach "signed in" without it |
| `Base64.encode`, `Base64.decode` | The standard alphabet with padding (tokens use the other one) |

Things the Postgres paper should know:

- **Password preparation.** The RFC wants passwords normalised (SASLprep).
  Postgres uses the raw bytes when a password isn't valid for it **[web]**.
  For ASCII passwords, normalising changes nothing, so the first version
  can accept printable ASCII and refuse anything else at start-up with a
  message, leaving the Unicode tables for when someone needs them.
- **Channel binding** (`SCRAM-SHA-256-PLUS`) ties the sign-in to the TLS
  connection and needs the server certificate's hash from the host's TLS
  (`tls-server-end-point`) **[web]**. Design the connection's type so it
  can offer that; build it later.
- **Cost.** One sign-in is about 0.5 ms on the host **[run]** (Python's
  OpenSSL binding; ours would be close). The pure version's 14 s is why
  this can't be Stitchwort even though it would be *correct*.
- **MD5 sign-in:** don't support it.

## 7. Stages

Sizes are agent hours **[guess]**, scaled from the samples here (SHA-256,
HMAC, the token check and SCRAM took minutes to write and passed first
time). After stage 1 the rest depend on each other only as the table says, so
most can be taken in any order.

| # | Stage | Needs | Size | Stop if |
|---|---|---|---|---|
| 1 | `sha256`, `hmacSha256`, `sameBytes`, `hmacVerify` as functions with definitions and host code; `Secret`; hex, base64 and base64url in Stitchwort with round-trip lemmas | `Bytes` ([http.md](http.md)) | 2 to 4 | Replacing a defined function with host code needs a kernel or elaborator change beyond what `Text` and `Nat` use: write that up first. Or the three runners can't be made to agree |
| 2 | `Token.check` for HS256, `Verified`, `Expect`, `Caller` over it, the soundness theorem of §2 | 1, `Clock` (SW-7670), the JSON reader | 3 to 5 | The theorem needs the JSON reader's internals: state it over the decoded claims instead and say so |
| 3 | `Entropy`, `SessionId`, UUID v4 and v7 | `IO.host` ([host-abilities.md](host-abilities.md)) | 1 to 2 | |
| 4 | SCRAM: `pbkdf2HmacSha256` and §6's functions, RFC 7677's exchange as the test | 1, 3 | 2 to 3 | Postgres's design (SW-7671) wants a different shape |
| 5 | Public keys: `verifySignature` for Ed25519, ES256, RS256; reading PEM and JWK; `TokenKey` | 1, 2 | 3 to 5 | Key parsing in Stitchwort passes 300 lines: parse on the host instead |
| 6 | Outgoing TLS in the connection | network connections (D4174) | 4 to 8 | It adds more than a few MB to the runtime or a minute to its build: report the numbers before merging |
| 7 | Webhooks: Stripe's and GitHub's schemes | 1, `Clock`, raw request bodies | 1 to 2 | |

Not planned: TLS on the listener, TLS written in Stitchwort, password
hashing (unless Q2), encryption of data (cookies, fields at rest), issuing
tokens signed with a private key, fetching keys from an issuer's URL (it
needs the HTTP client; until then keys are settings).

## 8. Questions for Matt

Each changes what gets built. Numbers are local to this note.

**Q1. Does the first service check tokens itself, or only trust the proxy?**
request-pipeline.md's first sign-in has the proxy check the token and pass
`x-user` with a shared secret. That still needs stage 1 (the secret is
compared on the host). The question is stage 2.
*Recommend: build stages 1 and 2; keep the proxy for TLS only.* Example:
with stage 2 the service reads `Authorization: Bearer eyJ…` itself and a
request that reaches it by another route, around the proxy, is still
refused. With the proxy only, anything that can reach the port and knows
one shared secret is every user at once.

**Q2. May a service hold passwords?**
*Recommend: no, not in the first version; std has no password hashing.*
Example: a service's users sign in at an identity provider, which gives
them a token the service checks. If yes, it is two more host operations
(Argon2id) and a `Password` type, about 2 hours **[guess]**, and it wants
the database first.

**Q3. Outgoing TLS is host code, not Stitchwort.**
D4174 says network connections first, protocols in Stitchwort. TLS is a
protocol.
*Recommend: TLS is the exception. `Net.connect` takes `tls := …` and the
host's library does all of it; HTTP and the Postgres protocol above it are
Stitchwort.* Example: the Postgres client asks for a connection with TLS,
then runs §6's exchange over it in Stitchwort. The alternative, a TLS
written in Stitchwort over host arithmetic as Haskell and OCaml have, is
months of work whose mistakes are silent. The other alternative, no TLS
and a private network or a sidecar, works for a database beside the
service and not for calling someone else's API.

**Q4. How are test keys and test callers kept out of production?**
(a) A mark, `@[testOnly]`, on `HmacKey.forTest`, `Verified.forTest` and
any fake, enforced by the compiler: a marked name can be used only inside
a `test` or another marked definition. A language feature, about 2 to 3
hours **[guess]**, and useful beyond cryptography (`Clock.fixed`, an
in-memory database). (b) No language change: a flag in the value, checked
when the listener starts, as the sample does.
*Recommend: (a).* Example: under (a), `def main … signedIn (HmacKey.forTest
"abc") …` doesn't compile, and neither does a handler that answers
`Caller.who` with `Verified.forTest admin`. Under (b) the first is caught
when the service starts and the second isn't caught.

**Q5. Which library is trusted?**
*Recommend: RustCrypto's `sha2`, `hmac` and `subtle` for stage 1 (pure
Rust, no C build, also builds for the browser), and move the lot to
`aws-lc-rs` when stage 6 brings `rustls`, so there is one library in the
end.* Easy to change later: every operation has a definition and an
agreement test, so swapping the code behind it changes no program. The
alternative is `aws-lc-rs` from the start: one library throughout, at the
price of a C toolchain in the runtime's build now.

## 9. What is unverified

- **Not built or run:** any host operation; a defined function replaced by
  host code (I didn't read how `Text` and `Nat` do it, so stage 1's size
  rests on a guess); `Bytes` (the samples use lists of numbers); the claims
  of a real token through a real JSON reader (the sample's `field` is a
  stand-in that splits text, labelled as one); public-key tokens; `Expect`
  (the sample checks expiry, not audience or issuer); `@[testOnly]`.
- **Timings** are one machine, one run or two each, with bit operations
  that work a bit at a time on unbounded numbers. Word-sized bit operations
  would make the pure hash much faster, and would not change §2.
- **The host figures** (0.05 ms, 0.5 ms) are Python's binding to OpenSSL,
  not a Rust library.
- **From the web check, not confirmed:** that crypton's SHA-256 is C at the
  file level (its description says C and assembly); that Lean's core has no
  cryptography (a negative; only third-party packages were found);
  Unison's user-facing names for its builtins; whether Haskell's `jose`
  blocks RS256-to-HS256 confusion by key type; Go's `crypto/tls` page was
  not re-read; that the "Breaking Bad" study's affected libraries included
  formally verified ones; that Jasmin's compiler provably keeps constant
  time. The pages were read through a tool that summarises, so quoted
  phrases may be trimmed.
- **My inferences, not sources':** the "20 rounds against 600,000" figure
  in §1.3; that a byte-by-byte comparison is practical to time on a local
  network and much harder across the internet.
- **Found on the way [run]:** a plain record or data type declared in the
  same namespace as an `abstract type` fails with `E-INTERNAL: deriving
  == … failed` (six-line reproduction in the lane's report). The samples
  keep their plain types in `Crypto.Claims` for that reason.

## Running the samples

From `docs/proposals/service-crypto/`, with a built `stitchwort`:

```
stitchwort test Crypto.Sha256 Crypto.Token Service.Demo   # 17 tests, about a second
stitchwort test Crypto.Scram                              # the RFC 7677 exchange, about 15 s
stitchwort check Crypto.Proved                            # a test vector as a theorem, about 27 s
stitchwort run Service.Demo.main
stitchwort run Service.Timing.main                        # about 16 s
stitchwort check Service.Forge                            # E-ABSTRACT
stitchwort check Service.Peek                             # E-ABSTRACT
```
