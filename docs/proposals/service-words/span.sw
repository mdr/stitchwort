-- Experiment for service-words.md, §2: the words a client is sent today when
-- a proof field fails on the way in, with one field and with a field a rule.
namespace Probe

import Std (Json, Result, SafeNat, Text)

@[json]
type Span = {
  start: SafeNat,
  finish: SafeNat,
  ok: start.value < finish.value ∧ finish.value ≤ 1440
}

@[json]
type NamedSpan = {
  start: SafeNat,
  finish: SafeNat,
  ordered: start.value < finish.value,
  sameDay: finish.value ≤ 1440
}

@[json]
type Ask = { wanted: Span }

@[json]
type NamedAsk = { wanted: NamedSpan }

def refusal (read: Result a Json.Error): Text := match read with
  | Ok _ => "read"
  | Err error => error.message

test "one proof field: the whole proposition, as source" :=
  refusal (Json.decodeText "{\"wanted\":{\"start\":900,\"finish\":600}}": Result Ask Json.Error)
    == "wanted: `Span` needs start.value < finish.value ∧ finish.value ≤ 1440"

test "a field a rule: only the rule that failed" :=
  refusal (Json.decodeText "{\"wanted\":{\"start\":900,\"finish\":1500}}": Result NamedAsk Json.Error)
    == "wanted: `NamedSpan` needs finish.value ≤ 1440"

test "two rules fail: only the first is reported" :=
  refusal (Json.decodeText "{\"wanted\":{\"start\":2000,\"finish\":1500}}": Result NamedAsk Json.Error)
    == "wanted: `NamedSpan` needs start.value < finish.value"
