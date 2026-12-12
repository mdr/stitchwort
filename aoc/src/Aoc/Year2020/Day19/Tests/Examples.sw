--| Day 19's puzzle examples: the first's rules and messages, and the
--| second's, whose count changes once rules 8 and 11 can repeat.

namespace Aoc.Year2020.Day19.Tests
import Aoc.Year2020.Day19 (..)
import Std (Fail, List, Result, Text)

def parsed (input: Text): Result Received Text := Fail.toResult (() => parseReceived input)

def example1: Text := """
  0: 4 1 5
  1: 2 3 | 3 2
  2: 4 4 | 5 5
  3: 4 5 | 5 4
  4: "a"
  5: "b"

  ababbb
  bababa
  abbbab
  aaabbb
  aaaabbb
  """

def example2: Text := """
  42: 9 14 | 10 1
  9: 14 27 | 1 26
  10: 23 14 | 28 1
  1: "a"
  11: 42 31
  5: 1 14 | 15 1
  19: 14 1 | 14 14
  12: 24 14 | 19 1
  16: 15 1 | 14 14
  31: 14 17 | 1 13
  6: 14 14 | 1 14
  2: 1 24 | 14 4
  0: 8 11
  13: 14 3 | 1 12
  15: 1 | 14
  17: 14 2 | 1 7
  23: 25 1 | 22 14
  28: 16 1
  4: 1 1
  20: 14 14 | 1 15
  3: 5 14 | 16 1
  27: 1 6 | 14 18
  14: "b"
  21: 14 1 | 1 14
  25: 1 1 | 1 14
  22: 14 14
  8: 42
  26: 14 22 | 1 20
  18: 15 15
  7: 14 5 | 1 21
  24: 14 1

  abbbbbabbbaaaababbaabbbbabababbbabbbbbbabaaaa
  bbabbbbaabaabba
  babbbbaabbbbbabbbbbbaabaaabaaa
  aaabbbbbbaaaabaababaabababbabaaabbababababaaa
  bbbbbbbaaaabbbbaaabbabaaa
  bbbababbbbaaaaaaaabbababaaababaabab
  ababaaaaaabaaab
  ababaaaaabbbaba
  baabbaaaabbaaaababbaababb
  abbbbabbbbaaaababbbbbbaaaababb
  aaaaabbaabaaaaababaa
  aaaabbaaaabbaaa
  aaaabbaabbaaaaaaabbbabbbaaabbaabaaa
  babaaabbbaaabaababbaabababaaab
  aabbbbbaabbbaaaaaabbbbbababaaaaabbaaabba
  """

test "the first example, 6 rules and 5 messages" :=
  let received := parseReceived example1
  (received.rules.numbered.length, received.messages.length) == (6, 5)
test "the first example's rule 1" := (parseReceived example1).rules.rule 1 == Some (Alternatives [[2, 3], [3, 2]])
test "the first example, the messages that match" :=
  let received := parseReceived example1
  (received.messages.filter received.rules.matchesCompletely |> .map (message => Text.fromList message.letters))
    == ["ababbb", "abbbab"]
test "the first example, part 1" := (parseReceived example1).matchingCount == 2

test "the second example, part 1" := (parseReceived example2).matchingCount == 3
test "the second example, part 2" := (parseReceived example2).withLoops.matchingCount == 12
test "the second example, part 1's messages" :=
  let received := parseReceived example2
  (received.messages.filter received.rules.matchesCompletely |> .map (message => Text.fromList message.letters))
    == ["bbabbbbaabaabba", "ababaaaaaabaaab", "ababaaaaabbbaba"]

test "a rule of one alternative of one rule" := (parseReceived "0: 1\n1: \"a\"\n\na\nb").matchingCount == 1
test "a message must match completely" := (parseReceived "0: 1 1\n1: \"a\"\n\na\naa\naaa").matchingCount == 1
test "a rule that refers to itself repeats" := (parseReceived "0: 1 | 1 0\n1: \"a\"\n\na\naaaa\nab").matchingCount == 2
test "the rules are productive" := [example1, example2].all (input =>
  let received := parseReceived input
  received.rules.productive && received.withLoops.rules.productive)
test "a rule that comes back to itself without reading isn't productive" :=
  not ((parseReceived "0: 0 | 1\n1: \"a\"\n\na").rules.productive)
test "main refuses rules that aren't productive" :=
  (parsed "0: 0 | 1\n1: \"a\"\n\na").map (received => Fail.toResult (() => received.requireProductive))
    == Ok (Err "a rule has an empty alternative, or can come back to itself without reading a letter")
test "main accepts the examples' rules" := [example1, example2].all (input =>
  let received := parseReceived input
  received.requireProductive == ())
test "such a rule still matches" := (parseReceived "0: 0 | 1\n1: \"a\"\n\na\naa").matchingCount == 1
test "the rules must be followed by a blank line" := not (parsed "0: \"a\"\na").isOk
test "a letter in quotes" := not (parsed "0: a\n\na").isOk
