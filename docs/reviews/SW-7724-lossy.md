# Review: `Bytes.toTextLossy`'s native against its definition (SW-7724)

Reviewed: commit `1889811a43` on `lane/SW-7614`: `Bytes.firstUtf8`,
`secondOfThree`, `secondOfFour`, `lossyChar`, `decodeLossy` in
`std/Bytes/Bytes.sw`, the native in `crates/rt/src/prims.rs`
(`String::from_utf8_lossy`), its pin in `natives.rs`, and the law in
`std/Bytes/Lossy.sw`. The programs are in [SW-7724-probes](SW-7724-probes/).
No cargo build; one `rustc` of a single file against std.

## Verdict: merge

The definition and `String::from_utf8_lossy` give the same text for every
sequence of bytes: by the argument in section 1, and by the check in section
2, which found no difference in about 4.5 thousand million comparisons. One comment claims a
little more than Rust's documentation says (finding 1); nothing else.

## 1. The argument, lead byte by lead byte

The standard's table 3-7 (Unicode 16.0, chapter 3,
https://www.unicode.org/versions/Unicode16.0.0/core-spec/chapter-3/), with
the definition's test beside each row:

| First byte | Second byte | Then | In the definition |
|---|---|---|---|
| 00..7F | | | `lead < 128` |
| C2..DF | 80..BF | | `194 ≤ lead ≤ 223`, `isContinuation second` |
| E0 | A0..BF | 80..BF | `secondOfThree`: lower bound 160 when `lead ≤ 224` |
| E1..EC | 80..BF | 80..BF | lower 128, upper 191 (`lead ≤ 236`) |
| ED | 80..9F | 80..BF | upper 159 (`lead ≤ 237`, after 236 is excluded) |
| EE..EF | 80..BF | 80..BF | upper 191 |
| F0 | 90..BF | 80..BF twice | `secondOfFour`: lower 144 when `lead ≤ 240` |
| F1..F3 | 80..BF | 80..BF twice | lower 128, upper 191 (`lead ≤ 243`) |
| F4 | 80..8F | 80..BF twice | upper 143 |

Each function is only called with its lead in range (`224 ≤ lead ≤ 239`,
`240 ≤ lead ≤ 244`), so `lead ≤ 224` means E0 and `lead ≤ 240` means F0.
`isContinuation` is `128 ≤ byte ≤ 191`.

- **C0, C1, 80..BF, F5..FF** match none of the four ranges: `(None, 1)`, one
  U+FFFD each. They begin no well-formed sequence, so the maximal subpart
  is "a subsequence of length one" (D93b, b).
- **A second byte outside the lead's row** (E0 80, ED A0, F0 80, F4 90):
  `(None, 1)`. Only the lead is replaced, and the second byte is read
  again as a start, so a bad byte that itself begins a good sequence (E2 then
  `41`, or E1 80 then E2 82 AC) is not swallowed: the count is always the
  length of the prefix that matched the table, never one more.
- **A third or fourth byte that isn't a continuation**: `(None, 2)` or
  `(None, 3)`, the bytes that did match.
- **Cut short by the end**: the clauses for one and two bytes left give the
  same lengths as the clauses with a wrong byte there: `(None, 2)` for E1 80
  at the end, `(None, 3)` for F1 80 80, `(None, 1)` where the second byte
  isn't allowed. "The initial subsequence of a well-formed code unit
  sequence" (D93b, a) in each case.
- **The code** of a well-formed sequence is the usual one, and
  `lossyChar`'s fallback to U+FFFD is never taken for it: ED's row keeps
  three-byte codes out of the surrogates, and F4's keeps four-byte codes at
  or under U+10FFFF, so `Char.fromNat` (a scalar-value test) succeeds.
- **`decodeLossy`** drops what `firstUtf8` counted, at least one byte, and
  emits one character for it; fuel equal to the length can't run out
  first, and `(None, 0)` comes only from no bytes.

Rust's side: `from_utf8_lossy` "will replace any invalid UTF-8 sequences
with U+FFFD" (https://doc.rust-lang.org/std/string/struct.String.html#method.from_utf8_lossy),
and of the invalid part of a chunk: "The returned slice will have a maximum
length of 3", "an unexpected byte was encountered or the end of the input
was reached unexpectedly", "Lossy decoding would replace this sequence with
U+FFFD" (https://doc.rust-lang.org/std/str/struct.Utf8Chunk.html). That is
consistent with the rule above and doesn't spell it out.

**Finding 1 (wording).** The comment on the native in `prims.rs` says its
rule is "the one Rust documents for `Utf8Chunk::invalid` ... which is the
Unicode Standard's (chapter 3, D93b)". The documentation gives the length
limit and the two causes, not the words "maximal subpart" or where an
invalid part ends when a second byte is out of its row. What makes them the
same is the behaviour, checked below with rustc 1.99.0; the comment should
say that and point at the agreement test, which is what would notice a
change.

## 2. The check

`lossy.rs.txt` (compiled with `nix develop -c rustc -O`, rustc 1.99.0) holds
the definition transcribed clause for clause on `u32` byte values, and
compares its output with `String::from_utf8_lossy`:

| Sequences | Compared | Differ |
|---|---|---|
| every sequence of 0 to 3 bytes | 16,843,009 | 0 |
| every sequence of 4, 5 and 6 bytes from 24 bytes | 331,776; 7,962,624; 191,102,976 | 0 |
| every sequence of 4 bytes | 4,294,967,296 | 0 |

The 24 bytes are both ends of every class that table 3-7 and the
definition's constants tell apart: 00, 7F, 80, 8F, 90, 9F, A0, BF, C0, C1,
C2, DF, E0, E1, EC, ED, EE, EF, F0, F1, F3, F4, F5, FF. Both decoders look
at most four bytes ahead and decide by class, so six bytes from these put
every class in every place of a four-byte window, with every kind of byte
before and after it.

**How the transcription was checked against the `.sw`.** Not by reading
alone. `table.sw` prints, with the lane's compiler and std, what
`Bytes.decodeLossy` itself gives for 52,841 sequences: the empty one, every
sequence of one to three of the 24 bytes, and every sequence of four from
one byte of each of 14 classes. `lossy table` prints the same lines from the
transcription. The two outputs are identical (`diff`, no lines). The same
run compared the runner's native `toTextLossy` with the definition on each
of them: no line differed.

## 3. Odd values

- **A `Byte` with an unproved bound** never reaches the native: a `Bytes`
  buffer is built only from numbers under 256 (`bytes_build_cost` refuses
  the list with `UnprovedByte`, D3820), as for `toText`. In the definition
  such a number is a lead over 244 or a non-continuation, one U+FFFD.
- **A piece of a shared buffer** goes to Rust as `as_slice()`, the piece's
  own start and length. `edge.sw`: `("a€b😀c".utf8.slice 2 8).toTextLossy`
  is U+FFFD, U+FFFD, `b`, U+FFFD, the definition's answer on those six
  bytes, on `run` and `run --js`. The lane's agreement program cuts its
  texts at every pair of ends.
- **No bytes**, and an empty piece: the empty text, both runners.
- **Steps and memory.** Nothing is charged for the result, as nothing is for
  `toText`, and I found no limit `toText` respects that this passes. The
  characters out are never more than the bytes in, so a text's limit
  (`u32::MAX` characters) holds because the `Bytes` limit did. Its UTF-8 can
  be three times the input (20,000 bytes of FF give 20,000 characters,
  60,000 bytes of UTF-8), but a text is stored at the width of its widest
  character (`Text::from(&str)`), so `toText` on ASCII with one four-byte
  character already stores four bytes for each byte in. The growth can't be
  repeated: the result is well-formed, so its `utf8` decodes to the same
  length. What is new is the transient `String` Rust builds before the copy,
  up to three times the input, freed at once. In the counterexample search,
  where builders are charged by size, neither `toText` nor this is; if that
  matters it matters for both.

## 4. The law and the pin

`Bytes.utf8LossyRoundTrip ∀ (text: Text): text.utf8.toTextLossy = text` is
what the doc says ("A text's UTF-8 reads back as the text"), with no
condition, and uses no axioms (`axioms` on `law.sw`, which restates it by
that theorem). It says nothing about ill-formed bytes, and doesn't claim
to: those are the tests of tables 3-8 to 3-11 and the agreement program.

The pin, `8fa50163…4228`, is the hash the prelude snapshot in the same
commit records for `Std.Bytes.toTextLossy`. The hash covers what the definition
refers to: this commit left `toTextLossy`'s own line as it was and changed
only `decodeLossy` and what it calls, and the snapshot's hash for
`toTextLossy` moved (from `99013926…`). A native applies only when its
definition's hash matches, so a later edit to `firstUtf8` unbinds it; it
can't stay bound to other code.

## Not done

A cargo build or test run; the natively compiled runner (the native is in
`prims.rs`, which I take both the interpreter and compiled code to call; the
lane's agreement test is the check of that).
