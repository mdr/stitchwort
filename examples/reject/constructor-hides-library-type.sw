-- expect-error: E-NOT-A-TYPE
-- A constructor's name hides a library type's everywhere in its file: the
-- note says how to write the type in full.
type Kind = | Nat | Other

def twice (n: Nat): Nat := n + n
