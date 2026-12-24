# SW-8000: password sign-in to PostgreSQL (SCRAM-SHA-256), an independent review

Reviewed: `lane/SW-8000` at 848f8ec072, against `main`, on 24 Dec 2026. The
compiler used is the lane's own release build of that commit, copied; the
baseline is the batch 39 compiler with main's library. Probes and their
outputs are in `SW-8000-probes/` (as `.txt`, so nothing checks them).

## Verdict

**Merge.** No finding blocks it. Every native gave what its definition and
an outside implementation (Python's `hashlib`) give on every edge I tried;
a forged server was refused in all 57 dishonest cases, with no hang and no
crash; a real PostgreSQL 18.7 accepted the sign-in for awkward names,
passwords and iteration counts. Two things want tickets soon (findings 1
and 2), one small fix is a line (finding 4), and one sentence of
`docs/trusted-crypto.md` is too strong (finding 3).

## Findings, most serious first

### 1. Medium, already on main: native code crashes where a shared partial application of a step-charged native runs out of steps

`SW-8000-probes/native-crash.sw.txt`, input `3`, `run --native`:

    let slow := Crypto.pbkdf2HmacSha256 p p
    IO.print "a ${([1].map slow).length}"
    IO.print "b ${([Nat.pow 2 (n + 67)].map slow).length}"

Exit 139 (SIGSEGV), nothing printed, not even line `a`. The machine prints
`a 1` and then "ran out of resources", which is right. With only the second
use, or with the function written out at each use, native code is right
too. The same crash happens with `Text.repeat "ab"` in place of the new
native, on main's compiler (`native-crash-on-main.sw.txt`, batch 39), so
this change did not cause it; the new native is one more way to reach it.
SCRAM itself can't reach it (the count is checked against the limit and the
function is called directly). Worth a ticket of its own, for whoever owns
native code's out-of-steps path.

### 2. Medium: where there are no natives (`--js`, the reference evaluator), a sign-in takes minutes, and a hostile server can ask for hours

Measured with `js-rounds.sw.txt`: 16 rounds cost about 0.55 s of CPU more
than 1 round under `--js`, so about 35 to 60 ms a round: 4,096 rounds
(PostgreSQL's default) are two to four minutes, and the default
`scramRoundsAtMost` of 1,000,000 is ten hours or more. `connectWithin`
bounds each wait for the server, not the arithmetic, so nothing stops it.
Natively the limit costs 0.7 s of CPU (`forged-server.sw.txt`, input `1`),
which is fine. The author says the slowness in the docs; what isn't said is
that the limit protects only runners with natives. Options: natives for
JavaScript (Node and browsers both have SHA-256 and PBKDF2 built in), or
a much lower limit where the definitions run as written. Not for this
merge. I did not check whether `Net.real` works under `--js` at all; if it
doesn't, this is only about the playground and tests.

### 3. Low: `docs/trusted-crypto.md` says the checker never runs this code; one path does, harmlessly

"The kernel never runs this code. `stitchwort-core` and the elaborator
don't depend on the runtime crate" is true of the crates (checked with
`cargo tree`: neither has `stitchwort-rt`, `sha2`, `hmac` or `subtle`). But
the driver hands the elaborator a function into the runtime
(`crates/driver/src/driver.rs:1416`, `counterexample_runner`), and the
counterexample search runs its checkers there, natives included, while a
file is being checked. It can't change what is accepted: its result is a
note or a warning, and a counterexample found there is run again on the
reference evaluator before it is shown
(`crates/elab/src/counterexample/mod.rs:994`). A wrong native could at
worst hide a counterexample, or produce the "please report it" note. The
page should say this in its "Proofs" section, since it is the one place
checking touches the natives.

### 4. Low: under `--js`, `entropy.bytes` with a negative count throws where native code answers nothing

`entropy.sw.txt`: `IO.host ("entropy.bytes", Host.Wire.Number (0 - 1))` is
`Absent` on the machine and in native code, and under `--js` ends the
program: "ran out of resources: Invalid typed array length: -1". The
table's JavaScript tests `count <= 1024n` but not `count >= 0n`
(`crates/rt/src/host/table.rs`). `Entropy.system` can't send a negative
count (it sends a `Nat`), so only a program calling `IO.host` itself sees
it. One condition fixes it; a test beside the Rust one should cover `--js`.

### 5. Low, a decision: no lower limit on the iteration count

`i=1` is accepted (forged server, "count 1": signed in). A server that
doesn't know the password can name one round and its own salt, take the
client's proof and hang up; the proof lets it test password guesses at one
round a guess, not 4,096. This is how SCRAM is, and PostgreSQL's own client
does the same (`fe-auth-scram.c` rejects only `iterations < 1`); RFC 7677
§4 asks servers for "at least 4096" and asks nothing of clients. A setting
`scramRoundsAtLeast` would close it at the price of refusing a real server
configured lower (PostgreSQL lets an administrator set `scram_iterations`;
I signed in to a role made with 1). See "Decisions for Matt".

### 6. Low: one step a round under-charges long runs

A count of 2^40 + 1 is refused as out of steps at once, on the machine, in
native code and in a built executable, and so is 2^64 + 1 (`huge-count`).
But 2^33 was let through by the default limit and ran until my 60 s
timeout: at about 0.7 µs a round that is an hour and a half that no step
limit interrupts, where the definition as written would have run out of
steps long before. The answer is never wrong, only late. Charging the
round's real cost (two SHA-256 blocks are worth far more than one step)
would make the limit mean the same on both. The charge can't overflow: both
adds saturate (`machine.rs` `charge`, `native_abi.rs` `charge_prim`).

### 7. Low: text the server chose goes into `describe` as it came

`NotOffered mechanisms` joins every mechanism name the server sent, with no
limit short of the message limit (1 MB by default), and `ServerSaid` keeps
100 characters, unescaped. Neither holds a secret, but a hostile server
puts control characters and as much text as it likes into whatever logs
the failure. A cap on the mechanism list and escaping would do. An empty
list reads "the server offers , not SCRAM-SHA-256".

### 8. Note: `Proved.expected` (the author's question)

It is the ServerSignature, `HMAC(ServerKey, AuthMessage)`, and it is
printed: `"${proved}"` and `"${signIn}"` show its 32 bytes
(`shown.sw.txt`), while the password shows as `***`. It is not a secret in
the way the password or the salted password is: an honest server sends it
in the clear a moment later, and what it gives a guesser (a way to test a
password against a recorded exchange) the client's proof on the wire
already gives. Its one sensitive moment is before the server answers:
whoever has it then, and sits on the path, can finish the exchange as the
server for that one sign-in. Anyone who can read it then can read the
process's memory, password included, so this is no new exposure. My answer:
fine as it is; hiding it from `Show` (as `Secret` is hidden) would be tidy
and cheap, and I would do it in a follow-up, not hold the merge. Neither
the password, the salted password, the client key nor the stored key is in
any value `prove` returns, any `Refusal`, or anything shown (checked by
searching what is shown for the salted password's bytes and the password).

### 9. Note: `Entropy.predictable`

Its doc says "nothing random about them ... Never for a real program", and
it is the only handler besides `Entropy.system` and `Entropy.none`. Nothing
stops `Entropy.predictable 0 (() => Postgres.connect settings)` in a real
program: then the client's nonce is the same every time, and a recorded
exchange can be played back to it by a false server. The name describes
what it does, not what it risks. See "Decisions for Matt".

## The questions, in the brief's order

**1. Native against definition.** Right everywhere I looked.
`edges.sw.txt` against Python's `hashlib` (`edges-expect.py.txt`), the same
output on the machine, in native code and in a built executable: SHA-256
of nothing, of 70,000 bytes, of slices of a larger `Bytes` (119 and 64
bytes long, the padding's edges); HMAC with keys of 0, 64, 65 and 1,000
bytes; PBKDF2 with 0, 1, 2, 3 and 70,000 rounds, an empty password and
salt, a 200-byte password; a count of 3 arrived at through numbers above
2^64 (`huge + 3 - huge`, a remainder, a quotient), which the runtime might
have held as a big number and taken for 2^64 rounds, and doesn't; `xor` of
unequal lengths and of nothing; `sameBytes` on equal slices of different
places, unequal lengths and nothing. `first-class.sw.txt`: the natives
passed as functions, partly applied, mapped and folded, again equal to
Python. The author's own tests pass (11 of `crypto::` run from the lane's
built binary: every runner's vectors, native against definition on the
machine and in native code, JavaScript, the long vectors, the scripted
sign-ins). Zero rounds are one round in both. 2^64 and more: out of steps
in both. Nothing panics: HMAC takes any key (tried to 1,000 bytes). The
only crash is finding 1, which is not this code's.

**2. Proofs.** No definition is replaced while a proof is decided: the
kernel and the elaborator can't reach the runtime's natives, by the crates'
dependencies, and `crates/core` mentions `Crypto` only as names in
`registry.rs`. The one path from checking into the runtime is the
counterexample search (finding 3), which decides nothing. I did not study
the test-result cache; a test is not a proof.

**3. Binding.** By the content hash of the definition, which covers what
it calls: with `92` changed to `93` in `Crypto.Hmac.over` in a copy of the
library (`binding.sw.txt`, `--std-dir`), `Crypto.hmacSha256` and
`Crypto.pbkdf2HmacSha256` at once give the edited definition's (wrong)
answers on the machine and in native code, and `Crypto.sha256`, untouched,
still gives the right one. A program's own `Crypto.sha256` (in its own
namespace, or in a file with none) runs as the program wrote it. The three
`pinned_hashes` tests that cover the rows pass. `audit --trust` lists the
three under "cryptography".

**4. The standards.** Read against RFC 2104 §2 (keys longer than a block
hashed first; ipad 0x36, opad 0x5C), RFC 8018 §5.2 (`U_1 = PRF(P, S ‖
INT(i))`, four bytes, most significant first), FIPS 180-4's padding and
schedule, RFC 4648 §3.3 and §3.5 (a decoder may refuse stray pad bits and
must refuse letters outside the alphabet), RFC 5802 §5.1 and §7, RFC 7677
§3 and §4; the quotations were fetched today. The definitions follow them.
Vectors not in the author's tests are those of question 1, and
`base64-gen.py.txt`: 40 random byte strings of every length from 0 to 39
against Python's `base64`, and 22 malformed texts, all refused.

**5. A dishonest server.** `forged-server.sw.txt`, its output beside it:
57 dishonest cases, all refused, none hung, none crashed, the password in
nothing sent or shown. Among them: no mechanisms, the wrong case, `-PLUS`
only, a name that only contains the right one; SASL's later messages
first; MD5; "accepted" at once, after our first message, before the final,
and before a right final; a cleartext request at each stage; a truncated
message at each stage; a nonce that differs in its last letter, is shorter,
or is empty; a salt of bad Base64; counts of 0, 00, nothing, -1, +5,
full-width digits, 1,000,001, 19 digits, 2^64; `m=` first; `e=` as the
first message; `r` or `s` twice; reordered; not UTF-8; a signature a byte
short, a byte long, empty, or one bit off; the final twice; no "accepted"
after a right final. Accepted, from a server that does know the password:
a nonce with nothing added (RFC 5802 §7 allows it and libpq accepts it), an
empty salt (the grammar allows it, libpq accepts it), `i=1` (finding 5),
`i` twice (the second is passed over as an extension), leading zeros, and
`m=` after `i` (the RFC reserves it only at the start). A count of
1,000,000, just under the limit, signs in after 0.7 s of CPU.

The user name: `Postgres.Scram.name` escapes `=` then `,`, the right order,
but `Postgres.connect` sends `n=` empty, as libpq does, and PostgreSQL
ignores the SCRAM name for the start-up message's (its manual, "SASL
Authentication"). A real PostgreSQL 18.7 signed in a role named `a,b=c`
(`real-roles`), and roles with a 100-character password (HMAC's long-key
path, against PostgreSQL's own code), 64 and 65 characters, a tab and
spaces, punctuation, 1 iteration and 100,000; a wrong long password got
28P01. PostgreSQL's SASLprep has no shortcut for ASCII, and uses the
password as it is where SASLprep refuses it (a tab is refused), so the
client's "ASCII as it is" agrees with the server on every ASCII password.

**6. Secrets.** Finding 8. No debug print was added in the Rust
(the diff's only `eprintln!` is a test saying it was skipped for want of clang).

**7. Entropy.** `read_exact` on a freshly opened `/dev/urandom`: a short
read or a failed open is `Absent`, and `Entropy.system` checks the length
again, so `None`, never fewer bytes. Nothing is kept between calls, so a
fork or a cached handler can't repeat a nonce; two draws differ on the
machine, in native code and under `--js`, in one handler or two. The
browser's is `crypto.getRandomValues`, the crypto-grade one; without
`globalThis.crypto` it is `None`. Counts of 0, 1, 18 and 1,024 give that
many; 1,025, 65,537 and 2^64 give `None` on all three. Findings 4 and 9.

**8. Compatibility.** Beyond `Entropy` in `Postgres.connect`'s and
`Postgres.connected`'s rows:

- A program whose namespace is `Crypto`, `Base64` or `Entropy` is now
  refused (E-NAMESPACE-RESERVED; `own-namespace.sw.txt` ran on the batch 39
  compiler). As for any new library namespace. Names such as
  `Crypto.sha256` defined inside another namespace, or in a file with
  none, still work and run the program's own definition.
- `Postgres.Failure` and `Postgres.SignIn.Step` each gained a constructor,
  so a program's `match` over all of either no longer covers them;
  `Postgres.SignIn` gained fields, so a record written out in full no
  longer checks; `Postgres.SignInWith` gained `Password`, which a program
  importing `Postgres.Frontend`'s `Password` too must now tell apart.
- A server that asks for SASL: with `PasswordSentInTheClear` it was
  `NotSupportedYet` and is now a SCRAM sign-in; with `NoPasswordSent` it
  was `NotSupportedYet "SASL (…)"` and is now `PasswordWanted`. Both better.

**9. Dependencies.** `Cargo.lock` only gains packages; no existing
package's version or checksum changed. Added: sha2 0.11.3, hmac 0.13.0,
subtle 2.6.1, digest 0.11.3, crypto-common 0.2.2, block-buffer 0.12.3,
hybrid-array 0.4.16, ctutils 0.4.9, cmov 0.5.4, typenum 1.20.1, as the
page lists them. Features: the three direct ones with
`default-features = false`; cargo turns on `digest`'s `block-api` and `mac`
and `typenum`'s `const-generics`, nothing else. Licences, from each crate's
own `Cargo.toml` in the registry: as stated (ctutils and cmov say
"Apache-2.0 OR MIT", the same pair). `stitchwort-rt` checks for
`wasm32-unknown-unknown` with them.

## Not checked

- A run in a browser or the playground: only that the runtime compiles for
  wasm32.
- Executables built with `--optimize` (clang): I built with `--native`
  only, and skipped the author's built-programs test.
- Whether `subtle`'s comparison is constant-time in the built code, and the
  crates' own source: no audit.
- A machine without `/dev/urandom`, or not Unix.
- The whole `Postgres` test files beyond the four new ones, the hash
  snapshots, clippy and the guide's examples.
- The run's default step limit: I know only that it lies between 2^33 and
  2^40.

## Decisions for Matt

1. **A least iteration count** (finding 5). Recommendation: yes, a setting
   `scramRoundsAtLeast` defaulting to 4,096 (RFC 7677's figure and
   PostgreSQL's default), as a follow-up: the default refuses only servers
   deliberately set lower, and the setting lets a program allow them.
2. **`Entropy.predictable`'s name** (finding 9). Recommendation: rename it so
   the call site says the risk, `Entropy.predictable`, in a follow-up; the
   doc is already clear.
3. **Hide `Proved.expected` from `Show`** (finding 8). Recommendation: yes,
   small, follow-up.

## Tickets worth filing

- Native code: SIGSEGV when a shared partial application of a step-charged
  native runs out of steps (finding 1; reproduces on main with
  `Text.repeat`).
- `Crypto` natives for JavaScript, or a lower SCRAM limit where there are
  none (finding 2).
- `entropy.bytes` under `--js`: refuse a negative count (finding 4).
- `docs/trusted-crypto.md`: name the counterexample search (finding 3).
- PBKDF2's step charge (finding 6); server text in `describe` (finding 7).
- The forged-server cases as a test: they run in a second and cover far
  more of the state machine than the five scripted tests do.
