# The cryptography a program trusts

`Crypto.sha256`, `Crypto.hmacSha256`, `Crypto.pbkdf2HmacSha256`,
`Crypto.sameBytes` and `Crypto.xor` are defined in the standard library
(`crates/elab/src/std/Crypto/Crypto.sw`), and when a program runs, Rust
library code runs in their place (D4207, provisional). This page says what
that makes trusted, file by file, and what holds it to the definitions. A
program's own list is in `stitchwort audit --trust`, under "cryptography".

## What is trusted, and why

| Where | What it is | Why it is trusted |
|---|---|---|
| `crates/rt/src/crypto.rs` | Five functions of our own, about 40 lines: they pass bytes to the crates below, and loop (PBKDF2's rounds) and exclusive-or. No `unsafe`. | It is the code that answers in place of the definitions. Tested against them; not proved. |
| `crates/rt/src/natives.rs` (`BYTES_NATIVES`, the five `Crypto` rows) | Which definition each native replaces, by the definition's content hash. | A wrong row would run the wrong function. A row whose hash no longer matches switches the native off (the definition runs as written): `stitchwort` warns whoever edited the library, and `pinned_hashes` and the comparisons below fail until somebody has looked. The steps are in [natives.md](natives.md). |
| `crates/rt/src/prims.rs` (`bytes`, the five arms) | Reads the arguments and calls `crypto.rs`. | Argument order. Covered by the same tests. |
| `crates/rt/src/host/table.rs` (`entropy.bytes`) | Reads `/dev/urandom`; under `--js`, `crypto.getRandomValues`. | A SCRAM nonce must be unguessable. It can't be tested for that; the code is ten lines and answers nothing rather than fewer bytes. |
| crate `sha2` 0.11.3 (MIT OR Apache-2.0, RustCrypto) | SHA-256, with the processor's SHA instructions where it has them. | The hash itself. |
| crate `hmac` 0.13.0 (MIT OR Apache-2.0, RustCrypto) | HMAC. | |
| crate `subtle` 2.6.1 (BSD-3-Clause, dalek-cryptography) | The comparison whose time doesn't depend on where two byte strings differ. Its authors call it a best effort. | The one property here that no definition states and no test checks. |
| what those bring in: `digest` 0.11.3, `crypto-common` 0.2.2, `block-buffer` 0.12.3, `hybrid-array` 0.4.16, `ctutils` 0.4.9, `cmov` 0.5.4 (all MIT OR Apache-2.0, RustCrypto), `typenum` 1.20.1 (MIT OR Apache-2.0); `cpufeatures` and `cfg-if` were in the tree already | Traits, buffers and fixed-size arrays for the above. | Compiled into the runtime. |

Several of these crates use `unsafe` inside (processor intrinsics, array
casts). Stitchwort's own code gained none. All are pure Rust and build for
`wasm32-unknown-unknown`, so the playground's runtime has them too. I
found no published audit of `sha2`, `hmac` or `subtle`
(docs/proposals/service-crypto.md §5).

The definitions' own files are not trusted in this sense: they are what the
functions mean, and the standards' examples are their tests
(`std/Crypto/Tests.sw`).

## What holds the library code to the definitions

Tested, never proved:

- `crates/cli/tests/running/crypto.rs`: the standards' examples on every
  runner (the reference evaluator, the machine, native code, JavaScript, and
  executables built with `--native` and `--optimize`); each native against
  its definition as written, on every length from 0 to 130 bytes and on
  random inputs from a printed seed (`STITCHWORT_CRYPTO_SEED` runs one
  again); and the long vectors (PBKDF2 with 80,000 iterations, RFC 7677's
  SCRAM exchange); scripted sign-ins, and 59 dishonest servers
  (`crypto/forged.sw`), each refused.
- `crates/rt/src/crypto.rs`'s unit tests, and `std/Crypto/Tests.sw`.
- `pinned_hashes` (`crates/driver/tests/library/pinned_hashes.rs`): each
  native applies to the definition it was written against. While one
  doesn't, the comparisons above fail too: they would compare a definition
  with itself.

Under `--js` and in the reference evaluator there is no library code: the
definitions run as written (slowly: a 4,096-round PBKDF2 takes
minutes). So there the comparison of native and definition compares a
definition with itself, and only the standards' examples say anything.

## Proofs

The kernel never runs this code, and nothing that decides whether a proof
is accepted does. `stitchwort-core` and the elaborator
don't depend on the runtime crate, and the kernel's own natives
(`crates/core/src/native.rs`) are arithmetic on `Nat` and `Int` and text,
none of them these. `byComputing` and `byDecision` unfold `Crypto.sha256`
as its definition, at about half a minute a block, exactly as before this
code existed. So no theorem can be made true or false by the library code;
what the library code can do is make a *running* program differ from what
was proved about it, as any native can.

`Crypto.sha256` was written another way after the natives were reviewed, so
that a proof about an unknown message stays small (SW-8771), and the three
natives over it were pinned again. That it is the same function is proved,
in [reviews/SW-8771-same-sha256.sw.txt](reviews/SW-8771-same-sha256.sw.txt).

One path does run the library code while a file is being checked: the
search for a counterexample to a statement that failed. The driver hands
the elaborator a function into the runtime (`counterexample_runner`,
`crates/driver/src/driver.rs`), and the search runs its candidates there,
natives included. It decides nothing: its result is a note or a warning
beside an error that already stands, never an acceptance, and a
counterexample it finds is run again on the reference evaluator, the
definitions as written, before it is shown
(`crates/elab/src/counterexample/mod.rs`, "Confirmed by the reference
evaluator"). A wrong native could at worst hide a counterexample, or
produce the note that asks for a report.

## The standards

- SHA-256: FIPS 180-4, <https://csrc.nist.gov/pubs/fips/180-4/upd1/final>
  (§3.2, §4.1.2, §4.2.2, §5.1.1, §5.3.3, §6.2).
- HMAC: RFC 2104 §2, <https://www.rfc-editor.org/rfc/rfc2104>; vectors RFC
  4231 §4.2, 4.3, 4.4, 4.7.
- PBKDF2: RFC 8018 §5.2, <https://www.rfc-editor.org/rfc/rfc8018>; vectors
  RFC 7914 §11.
- SCRAM: RFC 5802 §3, §5.1, §7; RFC 7677 §3;
  <https://www.postgresql.org/docs/current/sasl-authentication.html>.
