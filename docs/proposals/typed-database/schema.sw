-- Experiment for typed-database.md, §3: the schema as a file of data that a
-- command writes, and a theorem that a type's columns are in it.
namespace Probe

import Std (Bool, List, Nat, Option, Text, byDecision)

-- What a command would write from the database after its migrations: data, not types.
type SqlType = | BigInt | TextType | Timestamptz
type ColumnFact = { name: Text, kind: SqlType, nullable: Bool }
type TableFact = { name: Text, columns: List ColumnFact, unique: List Text }

def Schema.parcels: TableFact := {
  name = "parcels",
  columns = [
    { name = "id", kind = BigInt, nullable = False },
    { name = "tracking", kind = TextType, nullable = False },
    { name = "grams", kind = BigInt, nullable = False },
    { name = "courier", kind = BigInt, nullable = True }
  ],
  unique = ["tracking"]
}

-- What the `row` mark would give a type: its columns as the program reads them.
type Claim = { table: Text, columns: List ColumnFact, unique: List Text }

def Claim.fits (claim: Claim) (fact: TableFact): Bool :=
  claim.table == fact.name
    ∧ claim.columns.all (wanted => fact.columns.any (has => has == wanted))
    ∧ claim.unique.all (name => fact.unique.contains name)

def Parcel.claim: Claim := {
  table = "parcels",
  columns = [
    { name = "id", kind = BigInt, nullable = False },
    { name = "tracking", kind = TextType, nullable = False },
    { name = "courier", kind = BigInt, nullable = True }
  ],
  unique = ["tracking"]
}

theorem Parcel.fitsSchema: Parcel.claim.fits Schema.parcels = True := byDecision
