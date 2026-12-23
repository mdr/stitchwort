# SW-7735: the reader keeps its place

Probes for the change to `Http.Reader` in `crates/elab/src/std/Http/Wire.sw`
that answers W1 of [SW-7734-http-reader.md](../SW-7734-http-reader.md).
Stored as `.sw.txt`; copy to `.sw` to run, with `stitchwort run --std-dir
crates/elab/src/std FILE -- ARGS`.

- `agree.sw.txt`: for each line of "label TAB hex" on standard input,
  checks `Http.Wire.Tests.agreesHoweverCut`: a reader fed the bytes cut in
  two at every place, and a byte at a time, asked after each piece, gives
  the requests `Http.read` gives from the whole. Modes `cuts` (default
  limits) and `cutsmall` (limits of 40, 60, 3 lines, 10 bytes); `gen FROM
  TO` checks the library's own generated cases. The inputs are
  `../SW-7734-probes/fuzz.py 1 1500`, `11 20000` and `12 20000 small`.
- `cost.sw.txt`: SW-7734's cost probe, reading `reader.size` where it read
  `reader.buffer.length`, with one more kind, `length-samepiece`.

## Cost, before and after

Wall time of one run each on the same machine and compiler (the batch-5
binary), about 0.5 s of it start-up. "Before" is SW-7734's `cost.out`.

| Input | Writes | Before | After |
|---|---|---|---|
| 2,000 one-byte chunks, one chunk per write (12 KB) | 2,011 | 0.9 s | 0.7 s |
| 4,000 (24 KB) | 4,011 | 2.7 s | 0.8 s |
| 8,000 (48 KB) | 8,011 | 9.3 s | 0.6 s |
| 16,000 (96 KB) | 16,011 | 55 s | 0.7 s |
| 64,000 (384 KB) | 64,011 | not run | 1.0 s |
| 1,000,000 (6 MB, the most the body limit allows) | 1,000,011 | days, estimated | 3.1 s |
| 1,000 one-byte chunks, one byte per write (6 KB) | 6,061 | 2.1 s | 0.9 s |
| 2,000 (12 KB) | 12,061 | 6.7 s | 0.9 s |
| 4,000 (24 KB) | 24,061 | 28 s | 0.9 s |
| 16,000 (96 KB) | 96,061 | not run | 0.9 s |
| a 40 KB head, then a body one byte per write: 250, 500, 1,000 bytes | 40,000 + body | 2.1, 2.8, 4.0 s | 0.8, 0.9, 0.9 s |
| the same with a body of 100,000 bytes | 139,702 | about 4 minutes, estimated | 0.9 s |
| a body by length, one byte per write: 250,000, 500,000, 1,000,000 | the same | 4.4, 9.4, 31 s | 0.9, 1.2, 1.6 s |
| 1 MiB body by length, read once | 1 | 0.5 s | 0.7 s |
| 170,000 one-byte chunks, read once | 1 | 0.9 s | 1.1 s |
| the largest request line as 4,000 segments, as 4,000 pairs; 32 KB of headers; 200 reads each | 200 | 1.3, 1.6, 1.0 s | 1.5, 1.8, 1.2 s |
| no line end, one byte per write, to the 501 | 8,193 | 0.6 s | 1.0 s |
| headers with no blank line, 6 bytes per write, to the 431 | 5,503 | 0.8 s | 0.6 s |

The rows that were already linear moved within run-to-run noise (a few
tenths of a second on a loaded machine).

## Agreement with `Http.read`

Run on the final code, each case cut in two at every place and fed a byte
at a time, the reader's answers compared with `Http.read`'s after every
piece:

| Input | Cases | Failing |
|---|---|---|
| `fuzz.py 1 1500`, default limits | 1,500 | 0 |
| `fuzz.py 11 20000`, default limits | 20,000 | 0 |
| `fuzz.py 12 20000 small`, small limits | 20,000 | 0 |
| the library's own generated cases 0 to 299, both limits | 300 | 0 |

Two bugs planted in a copy of the library, to see the check fail: the
search for the head's blank line starting three bytes too late (1,061 of
the 1,500 fail, and most of the library's generated cases), and a chunk
waited for two bytes longer than it needs, so that a bad chunk ending is
refused late (5 of the 1,500 fail; the library's sampled test over
generated cases misses it, which is why `Wire.sw` has a hand-written case
for it).
