-- Experiment for postgres.md, §2: what the statement type turns away. Not in
-- `src`, so the project still checks; copy it there and run
-- `stitchwort check Refused` to see the errors quoted in the paper.
namespace Refused

import Pg (Error, Sql, Throw)
import Pg.Statement (Fixed, Row, Statement)
import Std (List, Result, Text)

-- A text is not a statement, however it was made: E-TYPE-MISMATCH.
def byText (postcode: Text): {Sql} Result (List Row) Error :=
  Sql.execute "select * from parcels where postcode = '${postcode}'"

-- A statement can't be built from its parts outside its home: E-ABSTRACT.
def byParts (postcode: Text): Statement :=
  { pieces = [Fixed ("select * from parcels where postcode = '" ++ postcode ++ "'")] }

-- Nor can one be edited: E-ABSTRACT.
def edited (statement: Statement) (postcode: Text): Statement :=
  { statement | pieces = statement.pieces ++ [Fixed postcode] }

-- Accepted today, and the gap: `Statement.template` stands in for a literal,
-- and nothing yet says its first argument must be one.
def gap (postcode: Text): Statement := Statement.template ["select * from parcels where postcode = '${postcode}'"] []
