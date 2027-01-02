-- `stitchwort doc Probe.two induct-refused.sw` has `Probe.two.induct`;
-- `three`, with one character more, and `prefix` don't.
namespace Probe

def two: List Char → List Char
  | ['a', 'b', ..rest] => two rest
  | [c, ..rest] => [c, ..two rest]
  | [] => []

def three: List Char → List Char
  | ['a', 'b', 'c', ..rest] => three rest
  | [c, ..rest] => [c, ..three rest]
  | [] => []

def prefix: List Char → List Char
  | "&lt;" ++ rest => ['<', ..prefix rest]
  | [c, ..rest] => [c, ..prefix rest]
  | [] => []
