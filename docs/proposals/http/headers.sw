-- A header value that cannot hold a line end (docs/proposals/http.md §4): a
-- literal is checked when compiled, a value made at run time when it is made.
namespace HttpHeaders

import Std (Text)

--| Text that can be a header's value: no control characters, so no line end.
def Clean (value: Text): Prop := value.all (c => 32 ≤ c.toNat ∧ c.toNat ≠ 127) = True

type HeaderValue = { text: Text, clean: Clean text }

def HeaderValue.of (text: Text) [auto clean: Clean text]: HeaderValue := { text, clean }

def HeaderValue.parse (text: Text): Option HeaderValue :=
  if h: text.all (c => 32 ≤ c.toNat ∧ c.toNat ≠ 127) = True then Some { text, clean = h } else None

def contentType: HeaderValue := HeaderValue.of "application/json"

test "a literal is checked when compiled" := contentType.text == "application/json"

test "a value made at run time is checked then" := (HeaderValue.parse "a\r\nSet-Cookie: x").isNone
