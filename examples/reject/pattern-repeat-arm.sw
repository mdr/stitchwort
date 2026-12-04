-- expect-error: E-PATTERN-REPEAT
-- A name written twice in one arm's patterns: the second `c` would hide the
-- first, so the arm would match any two colours. A repeat will mean "these
-- parts are equal" (docs/proposals/equality-patterns.md); until then it is
-- an error, and the note shows the condition that compares them.
type Color = | Red | Green

type Requirement = | AnyColor | Exactly (color: Color) | Clash

def merge: Requirement → Requirement → Requirement
  | AnyColor, other => other
  | Exactly c, Exactly c => Exactly c
  | _, _ => Clash
