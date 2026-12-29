# Changing a library definition that has a native

Some library definitions are run by code of our own instead of as they are
written: `Nat.add`, `Text.split`, `Crypto.sha256`. That code is a *native*. A
native is trusted to compute what its definition computes, so it is bound to
the one definition it was reviewed against, by content hash. A hash covers
everything the definition uses, so an edit to a helper counts; comments and
docs don't.

Each such definition has the line `-- Has a native, pinned by hash` above it
in the library.

## What an edit does

| The pin is in | An edited definition |
|---|---|
| `crates/rt/src/natives.rs` (text, `Int`, `Fin`, `Bytes`, `Crypto`, some of `Float`) | loses its native: programs run the definition as written, right and perhaps a hundred times slower |
| the same file, for `Array`, and for the types `Nat` and `Text` | stops every program that needs it from running |
| `crates/core/src/chars.rs` (the types `List` and `Char`, for compact text) | slows checking, and changes `Text`, so programs stop as in the row above |
| `crates/core/src/pins.rs` (`Nat`, `Float`, the effect rows) | is refused with the library, `E-BUILTIN`, since checking uses these natives |

For all but the last, `stitchwort check --std FILE` (or `check` with the file's
path), `test`, `run` and `build` print a warning, "native code is off for
changed library definitions", with each definition's name and new hash.
`check --std FILE` speaks for the natives of `FILE` and of every file that
uses it: after a change of `Nat/Bits.sw` it says that `Crypto.xor` is off, or
that `Crypto/Crypto.sw` doesn't check now and so can't be told of. The others
look at the definitions their program loaded. The editor doesn't show it. A
`stitchwort` installed with its own library never prints it.

## The steps, in order

1. See what is off: the warning's list, or `task pins:show` for every pin.
2. If you didn't mean to change what these definitions compute or how they
   are written, take the edit back. The hash returns to the pinned one.
3. Review each native against its new definition: does it still give the
   same result for every input? The runtime's are in
   `crates/rt/src/prims.rs` (cryptography in `crates/rt/src/crypto.rs`), the
   JS ones in `crates/js`, the kernel's in `crates/core/src/native.rs` and
   `float.rs`. If the meaning changed, change the native, and its cases in
   the agreement tests.
4. Only then pin the new hash, in the file above. A pin says that somebody
   did step 3. A changed `crates/core` pin is a change of what the kernel
   trusts: say so in the report.
5. Run `task test:natives`: `pinned_hashes::` (`stitchwort-driver`, binary
   `library`), then the agreement tests. `task test:natives LIST=1` lists
   them. Or run `pinned_hashes::` and those of what you changed: `crypto::`
   and `bytes::` (`stitchwort-cli`, `running`),
   `text_natives_agree_with_the_list_definitions` and
   `int_natives_agree_with_the_definitions` (`stitchwort-cli`,
   `extraction`), `machine::library_tests_agree` and the `machine::` tests of
   numbers and text (`stitchwort-rt`, `it`). They fail while a native they
   compare is off, since they would compare the definition with itself.

For the cryptography, [trusted-crypto.md](trusted-crypto.md) says what else
is trusted.
