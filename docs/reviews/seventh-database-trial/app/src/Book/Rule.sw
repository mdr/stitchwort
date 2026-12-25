namespace Book.Rule

import Std (Bool, Clock, Crypto, FieldOf, Fail, Http, Instant, Json, List, Nat, Option, Result, Sql, Throw)
import Std.Sql.Clash (Taken)
import Std.Http (ApiError, Response)
import Book.Data (..)
import Book.Data (Addresses, Contacts, Members, People, Teams)
import Book.Service (..)
import Book.Wire (..)

--| After a saved write each row of the table points at rows that are there.
--| The library says this of the rows that point at the table, and not of the
--| table's own.
theorem settlePresent ∀ (table: Sql.Table db row) (state after: db) (new: List row)
    (done: table.settle state new = Ok after) (reference: Sql.Reference db row)
    (listed: reference ∈ table.references):
    new.all (reference.present after) = True :=
  let same := table.settleIs state after new done
  match table.uniques.find (unique => (unique.kept new).not) with
    | None =>
      match missing: table.references.find (reference => (new.all (reference.present (table.put state new))).not) with
        | None =>
          let present := List.findNoneFails _ _ missing reference listed
          rewrite same then
            match new.all (reference.present (table.put state new)) with
              | True => byComputing

--| Every contact is of a team there is.
def Db.Homed (db: Db): Prop := ∀ (contact ∈ db.contacts) => ∃ (team ∈ db.teams) => team.id = contact.team

--| Contacts settled among the teams there are have their teams.
theorem settledHomed ∀ (db after: Db) (new: List Contact)
    (done: Contacts.table.settle db new = Ok after):
    after.Homed :=
  let present := settlePresent Contacts.table db after new done Db.contactTeam.out (Inl byComputing)
  rewrite Contacts.table.settleIs db after new done at present then
    rewrite Contacts.table.settleIs db after new done then
      (contact member =>
        let its := List.allMember _ _ present contact member
        let (team, there, same) := (List.anyReads _ _).forward its
        (team, there, arithmetic [same]))

-- What an add to the contacts is on the model.
def numbered: Sql.Made Db Contact := { table = Contacts.table, column = Sql.column .id }

theorem addHomed ∀ (db after: Db) (make: Nat → Contact)
    (id: Nat) (done: (Contacts.table.add make).Allows db (Ok (id, after))):
    after.Homed :=
  let (_, saved) := done
  match numbered.refusal (numbered.row make id) with | None => settledHomed db after _ saved

theorem changeHomed ∀ (db after: Db) (row: Contact)
    (done: (Contacts.table.change row).apply db = Ok after):
    after.Homed :=
  match Contacts.table.changeRefusal row with | None => settledHomed db after _ done

-- The other tables' writes leave the contacts as they were, and no team goes.

theorem teamAddHomed ∀ (db after: Db) (make: Nat → Team) (id: Nat)
    (before: db.Homed) (done: (Teams.table.add make).Allows db (Ok (id, after))):
    after.Homed :=
  rewrite (Teams.table.add make).savedIs db id after done then
    (contact member =>
      let (team, there, same) := before contact member
      (team, Inr there, same))

theorem memberAddHomed ∀ (db after: Db) (make: Nat → Member) (id: Nat)
    (before: db.Homed) (done: (Members.table.add make).Allows db (Ok (id, after))):
    after.Homed :=
  rewrite (Members.table.add make).savedIs db id after done then before

theorem addressAddHomed ∀ (db after: Db) (make: Nat → Address) (id: Nat)
    (before: db.Homed) (done: (Addresses.table.add make).Allows db (Ok (id, after))):
    after.Homed :=
  rewrite (Addresses.table.add make).savedIs db id after done then before

theorem addressDeleteHomed ∀ (db after: Db) (contact: Nat) (before: db.Homed)
    (done: (Addresses.table.delete .contact (Sql.is contact)).apply db = Ok after):
    after.Homed :=
  rewrite (Addresses.table.delete .contact (Sql.is contact)).savedIs db after done then before

theorem dropHomed ∀ (db after: Db) (id: Nat) (before: db.Homed)
    (done: (Addresses.table.delete .contact (Sql.is id) |> .then (Contacts.table.delete .id (Sql.is id))).apply db
      = Ok after):
    after.Homed :=
  rewrite (Addresses.table.delete .contact (Sql.is id) |> .then (Contacts.table.delete .id (Sql.is id))).savedIs db
          after done then
    (contact member => before contact (List.memFilter _ _ member).left)

-- The handlers that write

theorem letInKeeps ∀ (db: Db) (way: Sql.Way) (me: Person) (team: Nat) (new: NewMember) (before: db.Homed):
    Sql.keeps Db.Homed db way (Sql.outcome (() => letIn me team new)) :=
  Sql.Steps.keeps
    (Sql.Steps.transaction (now way kept =>
      match (membership team me.id).first.means way now with
        | None => .impossible
        | Some member =>
          match member.role != Owner with
            | True => .impossible
            | False => now way kept =>
              match ran: (Members.table.add (id => { id, team, person = new.person.toNat, role = new.role })).onModel
                  way now with
                | Ok (id, after) =>
                  (memberAddHomed now after _ id kept (Sql.Add.onModelSaved _ way now after id ran), byComputing)
                | Err (Taken _) => .impossible
                | Err _ => .impossible))
    before

theorem addressesSteps ∀ (contact: Nat) (addresses: List AddressBody):
    Sql.Steps [r := ApiError] Db.Homed (() => saveAddresses contact addresses) :=
  Sql.Steps.forEach [xs := addresses] (body now way kept =>
    match ran: (Addresses.table.add (id =>
          {
            id,
            contact,
            label = body.label,
            street = body.street,
            city = body.city,
            postcode = body.postcode,
            country = body.country
          })).onModel way now with
      | Ok (id, after) =>
        (addressAddHomed now after _ id kept (Sql.Add.onModelSaved _ way now after id ran), byComputing)
      | Err _ => .impossible)

--| Answering a contact with its addresses only reads.
theorem createdSteps ∀ (contact: Contact): Sql.Steps [r := ApiError] Db.Homed (() => Http.created (shown contact)) :=
  now way kept => byComputing

theorem createdWithSteps ∀ (contact: Contact) (addresses: List AddressBody):
    Sql.Steps Db.Homed (() => createdWith contact addresses) :=
  Sql.Steps.bind (addressesSteps contact.id addresses) (saved => createdSteps contact)

theorem addContactAtSteps ∀ (at: Instant) (me: Person) (team: Nat) (new: NewContact):
    Sql.Steps Db.Homed (() => addContactAt at me team new) :=
  Sql.Steps.transaction (now way kept =>
    match (membership team me.id).first.means way now with
      | None => .impossible
      | Some member =>
        match member.role == Reader with
          | True => .impossible
          | False => now way kept =>
            match ran: (newContact new team at).onModel way now with
              | Ok (id, after) =>
                rewrite ran then
                  (
                    addHomed now after _ id (Sql.Add.onModelSaved _ way now after id ran),
                    createdWithSteps (rowOf new team at id) new.addresses
                  )
              | Err (Taken _) => rewrite ran then .impossible
              | Err _ => rewrite ran then .impossible)

theorem addContactSteps ∀ (me: Person) (team: Nat) (new: NewContact):
    Sql.StepsWithClock Db.Homed (() => addContact me team new) :=
  match new.faults.isEmpty with
    | False => .impossible
    | True => time => Sql.Steps.withClock (addContactAtSteps _ me team new)

theorem addContactKeeps ∀ (db: Db) (way: Sql.Way) (at: Instant) (me: Person) (team: Nat)
    (new: NewContact) (before: db.Homed):
    Sql.keeps Db.Homed db way (Sql.outcomeAt at (() => addContact me team new)) :=
  (addContactSteps me team new).keeps before

theorem okSteps ∀ (contact: Contact): Sql.Steps [r := ApiError] Db.Homed (() => Http.ok (shown contact)) :=
  now way kept => byComputing

theorem replacedSteps ∀ (contact: Contact) (addresses: List AddressBody):
    Sql.Steps [r := ApiError] Db.Homed (() =>
      saveAddresses contact.id addresses
      Http.ok (shown contact)) :=
  Sql.Steps.bind (addressesSteps contact.id addresses) (saved => okSteps contact)

theorem changedWithSteps ∀ (row: Contact) (asked: Change (List AddressBody)) (addresses: List AddressBody):
    Sql.Steps Db.Homed (() => changedWith row asked addresses) :=
  match asked with
    | Keep => okSteps row
    | _ => now kept =>
      match ran: (Addresses.table.delete .contact (Sql.is row.id)).apply now with
        | Ok after => (addressDeleteHomed now after row.id kept ran, replacedSteps row addresses)
        | Err _ => .impossible

theorem editContactAtSteps ∀ (at: Instant) (me: Person) (id: Nat) (patch: ContactPatch):
    Sql.Steps Db.Homed (() => editContactAt at me id patch) :=
  Sql.Steps.transaction (now way kept =>
    match (contactById id).first.means way now with
      | None => .impossible
      | Some old => now way kept =>
        match (membership old.team me.id).first.means way now with
          | None => .impossible
          | Some member =>
            match member.role == Reader with
              | True => .impossible
              | False =>
                match patch.version.toNat != old.version with
                  | True => .impossible
                  | False =>
                    match (patch.over old).faults.isEmpty with
                      | False => .impossible
                      | True => now kept =>
                        let row: Contact :=
                          { rowOf (patch.over old) old.team at id | made = old.made, version = old.version + 1 }
                        match ran: (Contacts.table.change row).apply now with
                          | Ok after => (
                            changeHomed now after row ran,
                            changedWithSteps row patch.addresses (patch.over old).addresses
                          )
                          | Err (Taken _) => .impossible
                          | Err _ => .impossible)

theorem editContactSteps ∀ (me: Person) (id: Nat) (patch: ContactPatch):
    Sql.StepsWithClock Db.Homed (() => editContact me id patch) :=
  time => Sql.Steps.withClock (editContactAtSteps _ me id patch)

theorem editContactKeeps ∀ (db: Db) (way: Sql.Way) (at: Instant) (me: Person) (id: Nat)
    (patch: ContactPatch) (before: db.Homed):
    Sql.keeps Db.Homed db way (Sql.outcomeAt at (() => editContact me id patch)) :=
  Sql.StepsWithClock.keeps [service := () => editContact me id patch] (editContactSteps me id patch) before

theorem dropContactKeeps ∀ (db: Db) (way: Sql.Way) (me: Person) (id: Nat) (before: db.Homed):
    Sql.keeps Db.Homed db way (Sql.outcome (() => dropContact me id)) :=
  Sql.Steps.keeps
    (Sql.Steps.transaction (now way kept =>
      match (contactById id).first.means way now with
        | None => .impossible
        | Some old => now way kept =>
          match (membership old.team me.id).first.means way now with
            | None => .impossible
            | Some member =>
              match member.role == Reader with
                | True => .impossible
                | False => now kept =>
                  match ran: (Addresses.table.delete .contact (Sql.is id)
                        |> .then (Contacts.table.delete .id (Sql.is id))).apply now with
                    | Ok after => (dropHomed now after id kept ran, byComputing)
                    | Err _ => .impossible))
    before

theorem newTeamSteps ∀ (me: Person) (new: NewTeam): Sql.Steps Db.Homed (() => newTeam me new) :=
  match ([..blank "name" new.name, ..tooLong "name" 200 new.name]: List Fault).isEmpty with
    | False => .impossible
    | True => Sql.Steps.transaction (now way kept =>
      match ran: (Teams.table.add (id => { id, name = new.name })).onModel way now with
        | Err _ => .impossible
        | Ok (team, after) => (
          teamAddHomed now after _ team kept (Sql.Add.onModelSaved _ way now after team ran),
          now way kept =>
            match ran: (Members.table.add (id => { id, team, person = me.id, role = Owner })).onModel way now with
              | Err _ => .impossible
              | Ok (id, after) =>
                (memberAddHomed now after _ id kept (Sql.Add.onModelSaved _ way now after id ran), byComputing)
        ))

theorem newTeamKeeps ∀ (db: Db) (way: Sql.Way) (me: Person) (new: NewTeam) (before: db.Homed):
    Sql.keeps Db.Homed db way (Sql.outcome (() => newTeam me new)) :=
  (newTeamSteps me new).keeps before

theorem numberSteps ∀ (id: Nat): Sql.Steps [r := ApiError] Db.Homed (() => id) := byComputing

theorem rowSteps ∀ (id: Nat) (addresses: List AddressBody):
    Sql.Steps [r := ApiError] Db.Homed (() =>
      saveAddresses id addresses
      id) :=
  Sql.Steps.bind (addressesSteps id addresses) (saved => numberSteps id)

theorem importRowSteps ∀ (at: Instant) (team row: Nat) (new: NewContact):
    Sql.Steps Db.Homed (() => importRow at team row new) :=
  now way kept =>
    match ran: (newContact new team at).onModel way now with
      | Err _ => rewrite ran then .impossible
      | Ok (id, after) =>
        rewrite ran then
          (addHomed now after _ id (Sql.Add.onModelSaved _ way now after id ran), rowSteps id new.addresses)

theorem importRowsSteps ∀ (at: Instant) (team: Nat) (faults: List RowFault) (rows: List (Nat, NewContact)):
    Sql.Steps Db.Homed (() => importRows at team faults rows) :=
  match (faults.sortOn .row).isEmpty with
    | False => .impossible
    | True => Sql.Steps.mapThen ((row, new) => importRowSteps at team row new) (ids => byComputing)

theorem alreadyThereSteps ∀ (team: Nat) (rows: List (Nat, NewContact)):
    Sql.Steps Db.Homed (() => alreadyThere team rows) :=
  Sql.Steps.flatMapThen
    (some =>
      match isOneOf (.email: FieldOf Contact (Option Text)) (some.map Some) with
        | None => byComputing
        | Some among => now way kept => byComputing)
    (there => byComputing)

theorem checkedImportSteps ∀ (at: Instant) (team: Nat) (faults: List RowFault) (rows: List (Nat, NewContact)):
    Sql.Steps Db.Homed (() => checkedImport at team faults rows) :=
  Sql.Steps.bind (alreadyThereSteps team rows) (there => importRowsSteps at team _ rows)

theorem importAtSteps ∀ (at: Instant) (me: Person) (team: Nat) (faults: List RowFault) (rows: List (Nat, NewContact)):
    Sql.Steps Db.Homed (() => importAt at me team faults rows) :=
  Sql.Steps.transaction (now way kept =>
    match (membership team me.id).first.means way now with
      | None => .impossible
      | Some member =>
        match member.role == Reader with
          | True => .impossible
          | False => checkedImportSteps at team faults rows)

theorem importContactsSteps ∀ (me: Person) (team: Nat) (given: List Json):
    Sql.StepsWithClock Db.Homed (() => importContacts me team given) :=
  match given.length > 1000 with
    | True => .impossible
    | False => time => Sql.Steps.withClock (importAtSteps _ me team _ _)

theorem importContactsKeeps ∀ (db: Db) (way: Sql.Way) (at: Instant) (me: Person) (team: Nat)
    (given: List Json) (before: db.Homed):
    Sql.keeps Db.Homed db way (Sql.outcomeAt at (() => importContacts me team given)) :=
  (importContactsSteps me team given).keeps before

theorem personAddHomed ∀ (db after: Db) (make: Nat → Person) (id: Nat)
    (before: db.Homed) (done: (People.table.add make).Allows db (Ok (id, after))):
    after.Homed :=
  rewrite (People.table.add make).savedIs db id after done then before

theorem signUpWithSteps ∀ (token: Text) (new: NewPerson): Sql.Steps Db.Homed (() => signUpWith token new) :=
  now way kept =>
    match ran: (newPerson (Crypto.sha256Hex token) new).onModel way now with
      | Err _ => .impossible
      | Ok (id, after) =>
        (personAddHomed now after _ id kept (Sql.Add.onModelSaved _ way now after id ran), byComputing)

--| Of the part after the token is made, whatever the token: no law reads
--| through `Entropy`.
theorem signUpWithKeeps ∀ (db: Db) (way: Sql.Way) (token: Text) (new: NewPerson) (before: db.Homed):
    Sql.keeps Db.Homed db way (Sql.outcome (() => signUpWith token new)) :=
  Sql.Steps.keeps [service := () => signUpWith token new] (signUpWithSteps token new) before

theorem emptyHomed: ({ people = [], teams = [], members = [], contacts = [], addresses = [] }: Db).Homed :=
  contact member => member.impossible
