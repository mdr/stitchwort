#### L-METHOD-SECTION — 57, all “not mentioned by the fix log at all”

The fix log for each of these files reported `0 fixes, 0 refused, 0 skipped: nothing to write`. In a scratch repro I found the fixer silently declines when the lambda body ends in `)` (the diagnostic span ends one byte short, so the fixer re-parses an unbalanced expression) or when the lambda spans lines. These are the affected locations:

- `Common/Tests/Grid.sw:59:55`
- `Year2018/Day01/Proofs/Modular.sw:219:12`
- `Year2020/Day01/Proofs/Proofs.sw:227:105`
- `Year2020/Day11/Tests/Examples.sw:111:52, 146:27, 152:27`
- `Year2020/Day13/Proofs/Part1.sw:97:88`
- `Year2020/Day16/Spec/Spec.sw:81:23`
- `Year2020/Day16/Proofs/Part1.sw:16:27`
- `Year2020/Day16/Tests/Examples.sw:12:23, 12:54, 56:25, 64:26, 64:57`
- `Year2020/Day18/Tests/Examples.sw:42:37`
- `Year2020/Day20/Day20.sw:181:88`
- `Year2020/Day20/Proofs/Orientations.sw:174:67, 186:26`
- `Year2020/Day20/Tests/Examples.sw:16:25, 20:25, 22:55, 27:25, 41:25, 49:38`
- `Year2020/Day21/Tests/Examples.sw:15:25`
- `Year2021/Day04/Day04.sw:66:14`
- `Year2021/Day04/Spec/Spec.sw:34:19, 34:78`
- `Year2021/Day04/Proofs/Proofs.sw:110:11, 129:9`
- `Year2021/Day08/Day08.sw:94:18`
- `Year2024/Day02/Proofs/Dampener.sw:61:10, 64:46`
- `Year2024/Day05/Tests/Input.sw:27:19`
- `Year2024/Day06/Proofs/Part2.sw:70:12`
- `Year2024/Day07/Tests/Examples.sw:37:25, 40:25, 43:25`
- `Year2024/Day07/Tests/Input.sw:14:23`
- `Year2024/Day08/Tests/Input.sw:23:18`
- `Year2024/Day10/Tests/Examples.sw:205:43`
- `Year2024/Day10/Tests/Input.sw:16:61`
- `Year2024/Day13/Tests/Examples.sw:43:24, 49:24, 51:24`
- `Year2024/Day14/Tests/Examples.sw:81:27`
- `Year2024/Day16/Tests/Examples.sw:140:19`
- `Year2024/Day22/Proofs/Keys.sw:16:99` — multiline lambda
- `Year2024/Day24/Day24.sw:244:64`
- `Year2024/Day24/Proofs/Adder.sw:243:14`
- `Year2025/Day03/Tests/BruteForce.sw:23:21, 25:21, 27:21`
- `Year2025/Day03/Tests/Examples.sw:22:42, 24:21`
- `Year2025/Day07/Spec/Spec.sw:60:63`
- `Year2025/Day07/Tests/Spec.sw:17:26`

#### L-OPTION-MAP — 27

Refused with `its new term isn't convertible with the old`:

- `Common/Grid.sw:203:3`
- `Common/Offset.sw:59:3`
- `Common/Plane.sw:200:60`
- `Year2020/Day03/Spec/Spec.sw:20:72`
- `Year2020/Day08/Spec/Spec.sw:33:77`
- `Year2020/Day11/Day11.sw:80:5`
- `Year2021/Day15/Spec/Spec.sw:17:62`
- `Year2021/Day18/Day18.sw:102:5` (log said line 105 before the neighbouring fix)
- `Year2021/Day18/Spec/Spec.sw:44:7, 63:62, 82:7`
- `Year2024/Day16/Spec/Spec.sw:27:5, 38:5`
- `Year2024/Day16/Proofs/Paths.sw:13:5`
- `Year2024/Day20/Day20.sw:56:3`
- `Year2024/Day20/Spec/Spec.sw:23:3, 31:5`

Refused for causing another lint:

- `Common/Grid.sw:123:68` — “it would cause L-METHOD-SECTION: write this lambda as a method section: `.get …`”
- `Year2021/Day18/Day18.sw:122:54` — “it would cause L-METHOD-SECTION: write this lambda as a method section: `.maximum`” (log said line 125 before the neighbouring fix)

Refused because the fix would break proofs/callers:

- `Year2021/Day16/Day16.sw:186:37` — “fixing the convertible lints would cause an error in `andThen` … there is no `Option.flatMapCong`”, plus `.unfold` errors in `Proofs/Complete.sw` and `Proofs/Sound.sw`.
- `Year2021/Day18/Day18.sw:59:9` — “fixing the convertible lints would cause an error in `pairNoneParts`/`pairFound`/`pairHeight` … the value is a function, which has no namespace to look `.some`/`.none` up in”, and a `rewrite` warning in `pairFound`.

Not mentioned by the fix log at all:

- `Common/Elimination.sw:42:5`
- `Common/Offset.sw:50:3, 53:7`
- `Common/Plane.sw:203:5`
- `Year2020/Day08/Day08.sw:116:3`
- `Year2021/Day16/Day16.sw:201:33`

#### L-NAMED-ARGUMENTS — 6

- `Common/Proofs/GridGraph.sw:200:49` — not mentioned by the fix log (`0 fixes, 0 refused, 0 skipped`).
- `Year2024/Day17/Tests/Examples.sw:108:15, 108:37, 108:68, 108:88, 109:32` — fixed by the tool, then hand-reverted: `Nat.xor` is symmetric, so `m`/`n` add nothing and the calls stay positional.

### Unsure / notes

- I left the 57 method-section hints in place rather than hand-applying them, because the brief’s step 6 explicitly allows “not mentioned by the fix log at all” and step 3 only asks for hand reverts of symmetric named-arguments fixes. The underlying cause looks like a span bug in the method-section fixer; the hints remain valid.
- The comma-separated `--fix` form in the brief is unsupported; I used one kind per command.
- `Common` is not a year, so its commit message says “aoc Common”; if a different grouping was intended, that is the only commit that departs from the `aoc YYYY` wording.
- Long option-map refusal messages were abbreviated in the list above; the full text is in the per-file logs under `/private/tmp/opencode/sw5232/`.
