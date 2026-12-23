-- Meant to be refused (E-AUTO-FALSE): a header value written with a line end in
-- it, the way one response is split into two, does not compile.
namespace HttpHeadersRefused

import Std (Text)

def Clean (value: Text): Prop := value.all (c => 32 ≤ c.toNat ∧ c.toNat ≠ 127) = True

type HeaderValue = { text: Text, clean: Clean text }

def HeaderValue.of (text: Text) [auto clean: Clean text]: HeaderValue := { text, clean }

def split: HeaderValue := HeaderValue.of "a\r\nSet-Cookie: x"
