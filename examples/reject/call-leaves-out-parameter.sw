-- expect-error: E-TYPE-MISMATCH
-- A call that leaves out a parameter before its last argument: the argument
-- after it is in its place, and the message names the parameter. An argument
-- that is wrong wherever it stands, and two that are swapped, keep the
-- message that says so.
import Std (Fail, List, Map, Nat, Text)

type Job = { id: Nat, title: Text }

def bill (job: Job) (days: Nat) (rate: Text) (notes: List Text := []): Text :=
  "${job.title} ${days} ${rate} ${notes.length}"

def job: Job := { id = 1, title = "roof" }

def middle: Text := bill job "daily"

def front: Text := bill 3 "daily" (notes := ["wet"])

def library: Map Text Nat := Map.insertWith Map.empty "k" (x y => x + y)

def checked (n: Nat) (small: n < 3) (label: Text): Text := label

def proof: Text := checked 2 "two"

def performs (tries: Nat) (body: () → {Fail} Nat): {Fail} Nat := body ()

def run: {Fail} Nat := performs (() => Fail.fail "no")

-- These keep the plain message.
def wrong: Text := bill job True

def swapped: Text := bill job "daily" 3

def forEach: List Text := ["roof"].map (Text.padLeft 3 4)

def aMethod: Text := "roof".padLeft 'x'
