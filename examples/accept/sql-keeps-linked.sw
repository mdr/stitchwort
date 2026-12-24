-- A rule about a handler that looks, counts, and then saves a row that points
-- at two other tables. Computed for unknown arguments, the save holds its
-- table's whole record several times over, and comparing that with the left
-- side of `same`, which is about any transaction, took the usual search of
-- `rewrite` past its budget; the transaction is found on the path through
-- `lend` (SW-8297).
import Std (Date, Fail, List, Nat, Option, Sql, Text, Throw)
import Std.Sql.Clash (Missing)

@[sql]
type Member = { id: Nat, name: Text }

@[sql]
type Tool = { id: Nat, name: Text }

@[sql]
type Loan = {
  id: Nat,
  tool: Nat,
  member: Nat,
  starts: Date,
  ends: Date,
  returned: Option Date
}

type Shed = { members: List Member, tools: List Tool, loans: List Loan }

def Shed.toolOf: Sql.Link Shed Loan Tool := Sql.link .loans .tool (to := .tools) (key := .id)

def Shed.memberOf: Sql.Link Shed Loan Member := Sql.link .loans .member (to := .members) (key := .id)

def Loans.table: Sql.Table Shed Loan :=
  Sql.table .loans (key := .id) |> .withMade .id |> .refersBy Shed.toolOf |> .refersBy Shed.memberOf

def overlapping (tool: Nat) (starts ends: Date): Sql.Query Shed Loan :=
  Loans.table.all
    |> .whereIs .tool tool
    |> .where .returned Sql.isNull
    |> .where .starts (Sql.atMost ends)
    |> .where .ends (Sql.atLeast starts)

def openOf (member: Nat): Sql.Query Shed Loan :=
  Loans.table.all |> .whereIs .member member |> .where .returned Sql.isNull

def newLoan (tool member: Nat) (starts ends: Date): Sql.Add Shed :=
  Loans.table.add (id => { id, tool, member, starts, ends, returned = None })

def lend (tool member: Nat) (starts ends: Date): {Sql Shed, Fail, Throw Text} Nat := Sql.transaction (() =>
  if (overlapping tool starts ends).any.fetch then Throw.throw "the tool is lent on one of those days"
  if (openOf member).total Sql.count |> .fetch ≥ 3 then Throw.throw "the member has three tools out"
  match (newLoan tool member starts ends).save with
    | Ok id => id
    | Err (Missing _ column _) => Throw.throw "no ${column} has that number"
    | Err _ => Throw.throw "the tool could not be lent")

--| Lending changes no tool.
theorem lendKeeps ∀ (tools: List Tool) (shed: Shed) (way: Sql.Way) (tool member: Nat) (starts ends: Date)
    (before: shed.tools = tools):
    Sql.keeps (now => now.tools = tools) shed way (Sql.outcome (() => lend tool member starts ends)) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      rewrite same then
        match (overlapping tool starts ends).any.value shed with
          | True => before
          | False =>
            match ((openOf member).total Sql.count).value shed ≥ 3 with
              | True => before
              | False =>
                match ran: (newLoan tool member starts ends).onModel way shed with
                  | Ok (id, after) =>
                    let saved := Sql.Add.onModelSaved (newLoan tool member starts ends) way shed after id ran
                    rewrite (newLoan tool member starts ends).savedIs shed id after saved then before
                  | Err (Missing _ _ _) => before
                  | Err _ => before
