-- A definition named like its namespace, imported by the name it starts
-- with, and a plain one beside it.
namespace Desk

import Desk.Schema (Schema, plain)

test "both" := Schema.current == 1 ∧ plain == 2
