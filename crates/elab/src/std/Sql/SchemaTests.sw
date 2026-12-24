import Sql.Kind (IntegerKind, TextKind)

-- `Sql.Table.faults` on the references between tables: each end's own
-- theorem finds what its own description has wrong.

type Sql.Schema.Tests.Account = { id: Nat, code: Nat, parent: Option Nat }

type Sql.Schema.Tests.Transfer = { id: Nat, payer: Nat, payee: Nat }

type Sql.Schema.Tests.Bank = {
  accounts: List Sql.Schema.Tests.Account,
  transfers: List Sql.Schema.Tests.Transfer
}

def Sql.Schema.Tests.payer: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link "transfers" (.transfers) (.payer) "accounts" (.accounts) (.id)

def Sql.Schema.Tests.payee: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link "transfers" (.transfers) (.payee) "accounts" (.accounts) (.id)

--| The payee by the account's other number, which the schema doesn't say.
def Sql.Schema.Tests.payeeByCode: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link "transfers" (.transfers) (.payee) "accounts" (.accounts) (.code)

--| An account under another: a table that points at itself.
def Sql.Schema.Tests.parent: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Account Sql.Schema.Tests.Account :=
  Sql.link "accounts" (.accounts) (.parent) "accounts" (.accounts) (.id)

--| The accounts, listing these links as pointing at them.
def Sql.Schema.Tests.accounts
    (from: List (Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account))
    (own: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Account Sql.Schema.Tests.Account):
    Sql.Table Sql.Schema.Tests.Bank Sql.Schema.Tests.Account :=
  let table :=
    Sql.table "accounts"
      (.accounts)
      (Sql.Shape.of ((id code: Nat) (parent: Option Nat) => ({ id, code, parent }: Sql.Schema.Tests.Account))
        |> .with (.id)
        |> .with (.code)
        |> .with (.parent))
      (key := (.id))
      |> .withReference Sql.Schema.Tests.parent
  from.foldLeft (table.withReferrer own) (sofar link => sofar.withReferrer link)

def Sql.Schema.Tests.transfers: Sql.Table Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer :=
  Sql.table "transfers"
    (.transfers)
    (Sql.Shape.of ((id payer payee: Nat) => ({ id, payer, payee }: Sql.Schema.Tests.Transfer))
      |> .with (.id)
      |> .with (.payer)
      |> .with (.payee))
    (key := (.id))
    |> .withReference Sql.Schema.Tests.payer
    |> .withReference Sql.Schema.Tests.payee

def Sql.Schema.Tests.bank: Sql.Schema :=
  let whole := (name: Text) => ({ name, kind = IntegerKind, nullable = False }: Sql.Schema.Column)
  {
    tables = [
      {
        name = "accounts",
        columns = [whole "id", whole "code", { whole "parent" | nullable = True }],
        key = ["id"],
        unique = [],
        references = [{ column = "parent", target = "accounts", key = "id" }]
      },
      {
        name = "transfers",
        columns = [whole "id", whole "payer", whole "payee"],
        key = ["id"],
        unique = [],
        references = [
          { column = "payer", target = "accounts", key = "id" },
          { column = "payee", target = "accounts", key = "id" }
        ]
      }
    ]
  }

test "Sql.Table.faults: two links between the same tables, and a table that points at itself, are no fault" :=
  (Sql.Schema.Tests.accounts [Sql.Schema.Tests.payee, Sql.Schema.Tests.payer] Sql.Schema.Tests.parent).faults
      Sql.Schema.Tests.bank
    == []
    ∧ Sql.Schema.Tests.transfers.faults Sql.Schema.Tests.bank == []

test "Sql.Table.faults: a referrer given another link than the reference is a fault of the table pointed at" :=
  (Sql.Schema.Tests.accounts [Sql.Schema.Tests.payer, Sql.Schema.Tests.payeeByCode] Sql.Schema.Tests.parent).faults
      Sql.Schema.Tests.bank
    == ["transfers.payee refers to accounts.id in the schema and is not in its referredBy",
      "the referredBy of accounts lists transfers.payee as referring to accounts.code, which the schema doesn't have"]

test "Sql.Table.faults: a table that points at itself by the wrong column is told so, and so is one link of two left out" :=
  let byCode := Sql.link "accounts" (.accounts) (.parent) "accounts" (.accounts) (.code)
  (Sql.Schema.Tests.accounts [Sql.Schema.Tests.payer] byCode).faults Sql.Schema.Tests.bank
    == ["accounts.parent refers to accounts.id in the schema and is not in its referredBy",
      "transfers.payee refers to accounts.id in the schema and is not in its referredBy",
      "the referredBy of accounts lists accounts.parent as referring to accounts.code, which the schema doesn't have"]

--| A link by columns of any one type, whose kind isn't known here.
def Sql.Schema.Tests.linkBy [auto stored: Sql.Stored k]
    (column: FieldOf Sql.Schema.Tests.Transfer k) (key: FieldOf Sql.Schema.Tests.Account k):
    Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link "transfers" (.transfers) column "accounts" (.accounts) key [alike := Sql.linkFaultsNone _ _ _ _ byComputing]

type Sql.Schema.Tests.Mixed = {
  number: Nat,
  signed: Int,
  perhaps: Option Nat,
  name: Text,
  nickname: Option Text,
  shut: Bool
}

test "Sql.linkFaults: columns of one kind link whatever their types and whether they may be null, and others don't" :=
  let faults := (column key: Sql.Field Sql.Schema.Tests.Mixed) => Sql.linkFaults "one" column "other" key
  (Sql.Schema.Tests.linkBy (.payer) (.id)).key.name == "id"
    ∧ faults (Sql.field (.perhaps)) (Sql.field (.signed)) == []
    ∧ faults (Sql.field (.number)) (Sql.field (.perhaps)) == []
    ∧ faults (Sql.field (.name)) (Sql.field (.nickname)) == []
    ∧ faults (Sql.field (.shut)) (Sql.field (.nickname))
      == ["one.shut is boolean and other.nickname is text: a column can only refer to one of its own kind"]

--| A row with a field in a column of another name, and a record in flat
--| columns.
type Sql.Schema.Tests.Slip = {
  id: Nat,
  bike: Text,
  load: Sql.Schema.Tests.Load
}

type Sql.Schema.Tests.Load = { grams: Nat }

--| A slip's columns, with `bike` in the given one.
def Sql.Schema.Tests.slipShape (bike: Sql.Column Sql.Schema.Tests.Slip Text):
    Sql.Shape Sql.Schema.Tests.Slip Sql.Schema.Tests.Slip :=
  Sql.Shape.of ((id: Nat) (bike: Text) (grams: Nat) => ({ id, bike, load = { grams } }: Sql.Schema.Tests.Slip))
    |> .with (.id)
    |> .withColumn bike
    |> .with (.load.grams)

--| A table of slips with these columns.
def Sql.Schema.Tests.slips (shape: Sql.Shape Sql.Schema.Tests.Slip Sql.Schema.Tests.Slip)
    [auto whole: Sql.Shape.Whole Sql.Schema.Tests.Slip shape.again]:
    Sql.Table (List Sql.Schema.Tests.Slip) Sql.Schema.Tests.Slip :=
  {
    name = "slips",
    shape,
    whole,
    key = Sql.unique (.id),
    rows = rows => rows,
    put = state new => new,
    stored = state new => byComputing
  }

test "Sql.Table.faults: a column called otherwise than its field is one, though the schema has it" :=
  let schema := (bike: Text) =>
    ({
      tables = [
        {
          name = "slips",
          columns = [
            { name = "id", kind = IntegerKind, nullable = False },
            { name = bike, kind = TextKind, nullable = False },
            { name = "load.grams", kind = IntegerKind, nullable = False }
          ],
          key = ["id"],
          unique = [],
          references = []
        }
      ]
    }: Sql.Schema)
  let renamed := Sql.Schema.Tests.slips (Sql.Schema.Tests.slipShape { Sql.column (.bike) | name = "bike_name" })
  let byHand :=
    Sql.Schema.Tests.slips
      (Sql.Schema.Tests.slipShape { name = "bike_name", get = .bike, put = slip bike => { slip | bike } })
  (Sql.Schema.Tests.slips (Sql.Schema.Tests.slipShape (Sql.column (.bike)))).faults (schema "bike") == []
    ∧ renamed.faults (schema "bike_name")
      == ["the column slips.bike_name is for the field `bike`, and a statement on the field would call it bike: a column with another name than its field isn't supported yet, so name the field bike_name"]
    ∧ byHand.faults (schema "bike_name")
      == ["the column slips.bike_name is written by hand and doesn't say which field it is for, so a statement could call it by another name: give the shape the row's field, `.with (.bike_name)`, with the field named as the column is"]
    ∧ ((schema "bike_name").compared [byHand.described]).stops.length == 1
