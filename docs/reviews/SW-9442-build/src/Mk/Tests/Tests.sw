namespace Mk.Tests
import Mk (..)
import Mk.Cli (answer, Answer)
import Std (Disk, Files, List, Result, Text, Throw)

def rules: Text := """
  # the whole
  app: main.o util.o
      cc -o app
  main.o: main.c util.h
  util.o: util.c util.h
  self: self
  ping: pong
  pong: ping
  café: 図
  図:
  """

def stamps: Text := "main.c 1\nutil.c 1\nutil.h 5\nmain.o 4\nutil.o 5\napp 9\n図 3\ncafé 3\n"

def disk: Disk := Disk.fromList [
  ("rules".toPath, rules),
  ("stamps".toPath, stamps),
  ("phony".toPath, "all: app\n.phony: all clean\napp: clean2\nclean:\nclean2:\n.phony: clean2\n"),
  ("empty".toPath, ""),
  ("twice".toPath, "a: b\n\nb:\na:\n"),
  ("noRule".toPath, "a: b\nwhat is this\n"),
  ("lost".toPath, "a: b\n"),
  ("stray".toPath, "  cc\n"),
  ("badStamp".toPath, "a 1\nb x\n")
]

def mk (arguments: List Text): Result Answer Text :=
  (Files.simulate disk (() => Throw.toResult (() => answer arguments))).snd

def fine (lines: List Text): Result Answer Text := Ok { lines, clean = True }

def found (lines: List Text): Result Answer Text := Ok { lines, clean = False }

test "order" := mk ["order", "rules", "app"] == fine ["main.o", "util.o", "app"]
test "levels" := mk ["levels", "rules", "app"] == fine ["main.o util.o", "app"]
test "stale: older than a shared need" := mk ["stale", "rules", "stamps", "app"] == found ["main.o", "app"]
test "the same time is up to date" := mk ["stale", "rules", "stamps", "util.o"] == fine []
test "a phony target is always out of date" := mk ["stale", "phony", "stamps", "clean"] == found ["clean"]
test "and so is what needs one" :=
  mk ["why", "phony", "stamps", "app"] == found ["app needs clean2, which is rebuilt", "clean2 is phony"]
test "phony targets have an order" := mk ["order", "phony", "all"] == fine ["clean2", "app", "all"]
test "why" :=
  mk ["why", "rules", "stamps", "app"] == found ["app needs main.o, which is rebuilt", "main.o is older than util.h"]
test "needs itself" := mk ["order", "rules", "self"] == Err "a cycle: self -> self"
test "two need each other" := mk ["order", "rules", "ping"] == Err "a cycle: ping -> pong -> ping"
test "cycles" := mk ["cycles", "rules"] == found ["ping -> pong -> ping"]
test "no cycles in an empty file" := mk ["cycles", "empty"] == fine []
test "names outside ASCII" := mk ["order", "rules", "café"] == fine ["図", "café"]
test "not in the file" := mk ["order", "rules", "nope"] == Err "no rule for 'nope'"
test "an empty file" := mk ["order", "empty", "a"] == Err "no rule for 'a'"
test "a source that exists is up to date" := mk ["stale", "rules", "stamps", "main.c"] == fine []
test "neither a rule nor a file" :=
  mk ["stale", "lost", "stamps", "a"] == Err "no rule for 'b', which a needs and which doesn't exist"
test "no such file" := mk ["cycles", "nowhere"] == Err "nowhere: no such file or folder"
test "a rule given twice" := mk ["order", "twice", "a"] == Err "twice:4: a second rule for 'a': the first is on line 1"
test "no rule" :=
  mk ["order", "noRule", "a"] == Err "noRule:2: not a rule: expected 'target: needs', got 'what is this'"
test "a stray command" := mk ["order", "stray", "a"] == Err "stray:1: a command with no rule above it: 'cc'"
test "a bad number" := mk ["stale", "rules", "badStamp", "app"] == Err "badStamp:2: not a whole number: 'x'"
