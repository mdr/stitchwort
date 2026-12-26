import Sql.Clash (Taken)
import Sql.Kind (IntegerKind, TextKind)
import Sql.Value (Whole)

-- `Sql.Table.faults` on the references between tables: each end's own
-- theorem finds what its own description has wrong.

@[sql]
type Sql.Schema.Tests.Account = { id: Nat, code: Nat, parent: Option Nat }

@[sql]
type Sql.Schema.Tests.Transfer = { id: Nat, payer: Nat, payee: Nat }

type Sql.Schema.Tests.Bank = {
  accounts: List Sql.Schema.Tests.Account,
  transfers: List Sql.Schema.Tests.Transfer
}

def Sql.Schema.Tests.payer: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link .transfers .payer (to := .accounts) (key := .id)

def Sql.Schema.Tests.payee: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link .transfers .payee (to := .accounts) (key := .id)

--| The payee by the account's other number, which the schema doesn't say.
def Sql.Schema.Tests.payeeByCode: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link .transfers .payee (to := .accounts) (key := .code)

--| An account under another: a table that points at itself.
def Sql.Schema.Tests.parent: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Account Sql.Schema.Tests.Account :=
  Sql.link .accounts .parent (to := .accounts) (key := .id)

--| The accounts, listing these links as pointing at them.
def Sql.Schema.Tests.accounts
    (from: List (Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account))
    (own: Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Account Sql.Schema.Tests.Account):
    Sql.Table Sql.Schema.Tests.Bank Sql.Schema.Tests.Account :=
  let table := Sql.table .accounts (key := .id) |> .refersBy Sql.Schema.Tests.parent
  from.foldLeft (table.referredToBy own) (sofar link => sofar.referredToBy link)

def Sql.Schema.Tests.transfers: Sql.Table Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer :=
  Sql.table .transfers (key := .id) |> .refersBy Sql.Schema.Tests.payer |> .refersBy Sql.Schema.Tests.payee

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
  let byCode := Sql.link .accounts .parent (to := .accounts) (key := .code)
  (Sql.Schema.Tests.accounts [Sql.Schema.Tests.payer] byCode).faults Sql.Schema.Tests.bank
    == ["accounts.parent refers to accounts.id in the schema and is not in its referredBy",
      "transfers.payee refers to accounts.id in the schema and is not in its referredBy",
      "the referredBy of accounts lists accounts.parent as referring to accounts.code, which the schema doesn't have"]

--| A link by columns of any one type, whose kind isn't known here.
def Sql.Schema.Tests.linkBy [auto stored: Sql.Stored k]
    (column: FieldOf Sql.Schema.Tests.Transfer k) (key: FieldOf Sql.Schema.Tests.Account k):
    Sql.Link Sql.Schema.Tests.Bank Sql.Schema.Tests.Transfer Sql.Schema.Tests.Account :=
  Sql.link .transfers column (to := .accounts) (key := key) [alike := Sql.linkFaultsNone _ _ _ _ byComputing]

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

--| For this library's tests: two columns alike in their first 63 bytes.
@[sql]
type Sql.Schema.Tests.Alike = {
  id: Nat,
  parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearOfTwentyOne: Nat,
  parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearOfTwentyTwo: Nat
}

test "Sql.Table.misnamed: two columns that PostgreSQL would take for one are a fault, and one long name isn't" :=
  let long := "parcelsThatWereCarriedByTheCouriersOfThisDepotInTheYearOfTwenty"
  let table: Sql.Table (List Sql.Schema.Tests.Alike) Sql.Schema.Tests.Alike := {
    name = "years",
    shape = Sql.Columns.shape,
    whole = Sql.Columns.whole,
    key = Sql.unique .id,
    rows = rows => rows,
    put = state new => new,
    stored = state new => byComputing
  }
  table.misnamed
    == [
      "the columns years.${long}One and years.${long}Two are one to PostgreSQL, which cuts a name at 63 bytes: give one of them a shorter name"
    ]
    ∧ Sql.cutAlike ["${long}One", "id", "${long}One"] == None
    ∧ Sql.cutAlike ["id", long, "${long}One"] == Some ("${long}One", long)

@[sql]
type Sql.Schema.Tests.Place = { id: Nat, hall: Nat, row: Option Nat, seat: Nat }

type Sql.Schema.Tests.Theatre = { places: List Sql.Schema.Tests.Place }

--| A seat's number is there once in each row of each hall.
def Sql.Schema.Tests.places: Sql.Table Sql.Schema.Tests.Theatre Sql.Schema.Tests.Place :=
  Sql.table .places (key := .id) |> .withUniqueAll (.hall, .row) (more := [Sql.field .seat])

def Sql.Schema.Tests.hall (unique: List (List Text)): Sql.Schema :=
  let whole := (name: Text) => ({ name, kind = IntegerKind, nullable = False }: Sql.Schema.Column)
  {
    tables = [
      {
        name = "places",
        columns = [whole "id", whole "hall", { whole "row" | nullable = True }, whole "seat"],
        key = ["id"],
        unique,
        references = []
      }
    ]
  }

test "Sql.Table.withUniqueAll: the columns are unique together, in the order given, and a null clashes with none" :=
  let table := Sql.Schema.Tests.places
  let adding := (hall: Nat) (row: Option Nat) =>
    (table.insert { id = 9, hall, row, seat = 4 }).apply {
      places = [{ id = 1, hall = 1, row = Some 2, seat = 4 }, { id = 2, hall = 1, row = None, seat = 4 }]
    }
  table.faults (Sql.Schema.Tests.hall [["hall", "row", "seat"]]) == []
    ∧ table.faults (Sql.Schema.Tests.hall [["row", "hall", "seat"]])
      == ["places (hall, row, seat) is unique here and not in the schema",
        "places (row, hall, seat) is unique in the schema and not here"]
    ∧ adding 1 (Some 2) == Err (Taken "places")
    ∧ (adding 2 (Some 2)).isOk
    ∧ (adding 1 None).isOk

test "Sql: a set that gives some columns of a constraint asks about rows that agree in the others" :=
  let asked :=
    (table: Sql.Table Sql.Schema.Tests.Theatre Sql.Schema.Tests.Place)
        (changes: List (Sql.Change Sql.Schema.Tests.Place)) =>
      (table.setGuards changes ((Sql.is 1).on .hall)).map (step =>
        (step.statement.text, step.statement.values, step.atRows))
  let taken := (count: Nat) => Some (count, Taken "places")
  let places := Sql.Schema.Tests.places
  asked places [Sql.to .hall 2, Sql.to .row (Some 3)]
    == [
      (
        "select 1 from \"places\" where (\"hall\" = $1) and \"seat\" is not null group by \"seat\" having count(*) > 1 limit $2",
        [Whole 1, Whole 1],
        taken 1
      ),
      (
        "select 1 from \"places\" where (\"hall\" = $1) and (\"seat\") in (select \"seat\" from \"places\" where (\"hall\" = $2 and \"row\" = $3) and ((\"hall\" = $4) is not true)) limit $5",
        [Whole 1, Whole 2, Whole 3, Whole 1, Whole 1],
        taken 1
      )
    ]
    -- Every column given: any two changed rows clash.
    ∧ asked places [Sql.to .hall 2, Sql.to .row (Some 3), Sql.to .seat 4]
      == [
        ("select 1 from \"places\" where \"hall\" = $1 limit $2", [Whole 1, Whole 2], taken 2),
        (
          "select 1 from \"places\" where (\"hall\" = $1 and \"row\" = $2 and \"seat\" = $3) and ((\"hall\" = $4) is not true) and exists (select 1 from \"places\" where \"hall\" = $5) limit $6",
          [Whole 2, Whole 3, Whole 4, Whole 1, Whole 1, Whole 1],
          taken 1
        )
      ]
    -- With a constraint of one column given too, two changed rows are refused already.
    ∧ (asked (places.withUnique .seat) [Sql.to .seat 4]).map .fst
      == ["select 1 from \"places\" where \"hall\" = $1 limit $2",
        "select 1 from \"places\" where (\"hall\" = $1) and (\"hall\", \"row\") in (select \"hall\", \"row\" from \"places\" where (\"seat\" = $2) and ((\"hall\" = $3) is not true)) limit $4",
        "select 1 from \"places\" where (\"seat\" = $1) and ((\"hall\" = $2) is not true) and exists (select 1 from \"places\" where \"hall\" = $3) limit $4"]
    -- The last change of a column counts, a null clashes with nothing, and a constraint not touched isn't asked about.
    ∧ asked places [Sql.to .row (Some 3), Sql.to .row None, Sql.to .hall 2] == []
    ∧ asked { places | unique = [] } [Sql.to .hall 2] == []

test "Sql.Schema.faults: each listed table's faults, and each table that isn't listed" :=
  let accounts := Sql.Schema.Tests.accounts [Sql.Schema.Tests.payee, Sql.Schema.Tests.payer] Sql.Schema.Tests.parent
  Sql.Schema.Tests.bank.faults [accounts.described, Sql.Schema.Tests.transfers.described] == []
    ∧ Sql.Schema.Tests.bank.faults [accounts.described]
      == ["the schema's table transfers is not in the program's list of tables: add its `.described`"]
    ∧ Sql.Schema.Tests.bank.faults [Sql.Schema.Tests.transfers.described, Sql.Schema.Tests.places.described]
      == ["the schema has no table places",
        "the schema's table accounts is not in the program's list of tables: add its `.described`"]

test "Sql.Described.withLeftOver: a column that older versions still use is no fault if a new row may leave it out and they can go on" :=
  let column := (name: Text) => ({ name, kind = TextKind, nullable = False }: Sql.Schema.Column)
  let faults := (left: List Sql.Schema.Column) (unique: List (List Text)) (described: Sql.Described) =>
    let schema: Sql.Schema :=
      { tables = [{ name = "clients", columns = [column "legal", ..left], key = ["legal"], unique, references = [] }] }
    (schema.faults [described]).map (fault => (fault.splitList ':').head.getOr fault)
  let table: Sql.Described := {
    name = "clients",
    faults = schema =>
      [
        for shape in schema.tables, column in shape.columns, if column.name != "legal" => "unread ${column.name}",
        for shape in schema.tables, names in shape.unique => "unique ${names.joinWith ","}"
      ]
  }
  let read := table.withLeftOver "name" Text
  let name := column "name"
  let begins :=
    (left: List Sql.Schema.Column) (unique: List (List Text)) (described: Sql.Described) (said: List Text) =>
      let found := faults left unique described
      found.length == said.length && (found.zip said).all ((fault, start) => fault.startsWith start)
  faults [{ name | filled = True }] [] table == ["unread name"]
    ∧ faults [{ name | filled = True }] [] read == []
    ∧ faults [{ name | nullable = True }] [["name"]] (table.withLeftOver "name" (Option Text)) == []
    ∧ begins [name] [] read ["clients.name is left over, must be given, and has no default"]
    ∧ begins [{ name | nullable = True }] [] read ["clients.name is left over, and may be null in the schema"]
    ∧ begins
      [{ name | filled = True }]
      []
      (table.withLeftOver "name" (Option Text))
      ["clients.name is left over, and is never null in the schema"]
    ∧ begins
      [{ name | filled = True }]
      []
      (table.withLeftOver "name" Nat)
      ["clients.name is left over, and is text in the schema and bigint in the versions"]
    ∧ begins [{ name | filled = True }] [["name"]] read ["clients.name is left over, and (name) is unique"]
    ∧ begins
      [{ name | filled = True }]
      []
      (read.withLeftOver "nmae" Text)
      ["clients.nmae is said to be left over, and the schema has no such column"]
    ∧ begins [] [] read ["clients.name is said to be left over, and the schema has no such column"]
    -- Two of one table.
    ∧ faults [{ name | filled = True }, { column "city" | nullable = True }] [] (read.withLeftOver "city" (Option Text))
      == []

type Sql.Tests.Rank = | Owner | Reader

def Sql.Tests.Rank.spelling: Spelling Sql.Tests.Rank :=
  Spelling.of (match
    | Sql.Tests.Rank.Owner => "owner"
    | Sql.Tests.Rank.Reader => "reader")

instance Sql.Tests.Rank.plain: Sql.Plain Sql.Tests.Rank := Sql.Tests.Rank.spelling.plain

instance Sql.Tests.Rank.stored: Sql.Stored Sql.Tests.Rank := Sql.Tests.Rank.spelling.stored

test "Spelling.stored: a word is read as its value, and an unknown one and a null are refused" :=
  let read := Sql.Tests.Rank.stored.read
  let words := ["owner", "reader"]
  read (Some "owner") == Ok Sql.Tests.Rank.Owner
    ∧ read (Some "Owner") == Err (Sql.Wrong.NotAWord "Owner" words)
    ∧ read None == Err Sql.Wrong.IsNull
    ∧ (Sql.Stored.option: Sql.Stored (Option Sql.Tests.Rank)).read None == Ok None
    ∧ (Sql.Stored.option: Sql.Stored (Option Sql.Tests.Rank)).read (Some "boss")
      == Err (Sql.Wrong.NotAWord "boss" words)
    ∧ ({ table = "members", column = "role", wrong = Sql.Wrong.NotAWord "boss" words }: Sql.Unread).words
      == "members.role: \"boss\" is no word of the type here, whose words are \"owner\" or \"reader\""

test "Sql.Schema.wordsOf: the words of a check that only lists them, and of no other" :=
  ["CHECK ((role = ANY (ARRAY['owner'::text, 'reader'::text])))",
    "CHECK ((\"role\" = ANY (ARRAY['owner'::text, 'reader'::text])))", "CHECK ((role = 'owner'::text))",
    "CHECK ((rank = 'owner'::text))", "CHECK (((role = 'owner'::text) OR (id > 7)))",
    "CHECK ((role = ANY (ARRAY['it''s'::text, 'reader'::text])))", "CHECK ((role <> 'owner'::text))"].map
    (Sql.Schema.wordsOf "role")
    == [Some ["owner", "reader"], Some ["owner", "reader"], Some ["owner"], None, None, Some ["it's", "reader"], None]

test "Sql.Schema.Table.wordFaults: a word that only the type or only the check has" :=
  let faults := (check: Text) =>
    let shape: Sql.Schema.Table := {
      name = "members",
      columns = [{ name = "role", kind = Sql.Kind.TextKind, nullable = False }],
      key = [],
      unique = [],
      references = [],
      checks = [check]
    }
    let field :=
      ({ name = "role", get = role => role, put = _ role => role }: Sql.Column Sql.Tests.Rank Sql.Tests.Rank).field
    shape.fieldFaults False field
  faults "CHECK ((role = ANY (ARRAY['reader'::text, 'owner'::text])))" == []
    ∧ faults "CHECK ((length(role) > 2))" == []
    ∧ faults "CHECK ((role = ANY (ARRAY['owner'::text, 'boss'::text])))"
      == ["members.role: the schema's check refuses \"reader\", a word of the type here: add it to the check in a migration",
        "members.role: the schema's check takes \"boss\", which is no word of the type here: a row with it couldn't be read"]
