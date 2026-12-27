import Sql.Pieces (Last)

-- Several adds in one transaction: an order and its lines, a list from a
-- request. `Sql.Add.onModel` and its laws are about one add; here is the same
-- for a list of them, and the step from there to a handler that loops. A file
-- of its own, so that only the proofs that use it load it.

--| What a database may answer adds saved one after another, each where the
--| one before left off: all saved, with the numbers made, in the adds' order,
--| and the state after the last; or refused, for a cause that some add has
--| where those before it were saved. [`Sql.Add.Allows`] for a list.
def Sql.Add.AllowsAll: (adds: List (Sql.Add db)) → (state: db) → (outcome: Result (List Nat, db) Sql.Clash) → Prop
  | [], state, Ok (keys, after) => keys = [] ∧ after = state
  | [], _, Err _ => Void
  | [add, ..rest], state, Ok (keys, after) =>
    match keys with
      | [] => Void
      | [key, ..later] =>
        ∃ (middle: db) => add.Allows state (Ok (key, middle)) ∧ Sql.Add.AllowsAll rest middle (Ok (later, after))
  | [add, ..rest], state, Err clash =>
    add.Allows state (Err clash)
      ∨ (∃ (key: Nat) (middle: db) => add.Allows state (Ok (key, middle)) ∧ Sql.Add.AllowsAll rest middle (Err clash))

--| What the model answers adds saved one after another: the numbers and the
--| state after the last, or the first refusal, after which no add is tried.
--| The first add is answered `way`, the next `way.next`, and so on.
def Sql.Add.allOnModel: (adds: List (Sql.Add db)) → (way: Sql.Way) → (state: db) → Result (List Nat, db) Sql.Clash
  | [], _, state => Ok ([], state)
  | [add, ..rest], way, state =>
    match add.onModel way state with
      | Err clash => Err clash
      | Ok (key, middle) => (Sql.Add.allOnModel rest way.next middle).map (saved => ([key, ..saved.fst], saved.snd))

--| Whatever the model answers several adds is an answer a database may give:
--| [`Sql.addOnModelAllowed`] for a list.
theorem Sql.Add.allOnModelAllowed ∀ (adds: List (Sql.Add db)) (way: Sql.Way) (state: db):
    Sql.Add.AllowsAll adds state (Sql.Add.allOnModel adds way state) :=
  match adds with
    | [] => (byComputing, byComputing)
    | [add, ..rest] =>
      let first := Sql.addOnModelAllowed add way state
      match ran: add.onModel way state with
        | Err clash => Inl first
        | Ok (key, middle) =>
          let one: add.Allows state (Ok (key, middle)) := Sql.Add.onModelSaved add way state middle key ran
          let later := Sql.Add.allOnModelAllowed rest way.next middle
          match others: Sql.Add.allOnModel rest way.next middle with
            | Err clash => Inr (key, middle, one, later)
            | Ok (keys, after) => (middle, one, later)

--| Adds the model saved were saved as a database may save them:
--| [`Sql.Add.onModelSaved`] for a list.
theorem Sql.Add.allOnModelSaved ∀ (adds: List (Sql.Add db)) (way: Sql.Way) (state after: db) (keys: List Nat)
    (ran: Sql.Add.allOnModel adds way state = Ok (keys, after)):
    Sql.Add.AllowsAll adds state (Ok (keys, after)) :=
  rewrite <- ran then Sql.Add.allOnModelAllowed adds way state

--| **And every answer a database may give several adds is one the model gives,
--| some way**: there are numbers for the adds to be given, whatever numbers
--| come `later`. So a theorem about every `way` leaves out no list of numbers:
--| [`Sql.Add.onModelEvery`] for a list. Proof idea: the numbers are those of
--| the one-add law, one add after another.
theorem Sql.Add.allOnModelEvery ∀ (adds: List (Sql.Add db)) (way: Sql.Way)
    (state: db) (outcome: Result (List Nat, db) Sql.Clash)
    (allowed: Sql.Add.AllowsAll adds state outcome):
    ∃ (keys: List Nat) => ∀ (later: List Nat) => Sql.Add.allOnModel adds { way | numbers = keys ++ later } state
      = outcome :=
  match adds, outcome with
    | [], Ok (keys, after) => ([], later => rewrite allowed.left, allowed.right)
    | [add, ..rest], Ok ([key, ..others], after) =>
      let (middle, one, more) := allowed
      let (first, isFirst) := add.onModelEvery way state (Ok (key, middle)) one
      let (keys, isRest) := Sql.Add.allOnModelEvery rest way middle (Ok (others, after)) more
      ([first, ..keys], later => rewrite isFirst (keys ++ later), isRest later)
    | [add, ..rest], Err clash =>
      match allowed with
        | Inl one =>
          let (first, isFirst) := add.onModelEvery way state (Err clash) one
          ([first], later => rewrite isFirst later)
        | Inr (key, middle, one, more) =>
          let (first, isFirst) := add.onModelEvery way state (Ok (key, middle)) one
          let (keys, isRest) := Sql.Add.allOnModelEvery rest way middle (Err clash) more
          ([first, ..keys], later => rewrite isFirst (keys ++ later), isRest later)

--| What is left of a transaction keeps the rule: `rest` is what its body has
--| still to do, the state is `now`, the next answer is given `way`, and
--| `start` is the state to go back to if it throws or fails. `ends` is said of
--| the state left at the end and what came of the handler, as in
--| [`Sql.keepsAnswering`]. A proof about a handler that is one transaction
--| comes to this by computing, once [`Sql.Closed.aroundIs`] has opened the
--| transaction and a `match` has answered what comes before the loop.
def Sql.Within (rule: db → Prop) (ends: db → Result (Result a r) Text → Prop) (closed: Sql.Closed) (start now: db)
    (way: Sql.Way) (rest: () → {Sql db, Fail, Throw r} a):
    Prop :=
  (Sql.piecesFrom (Sql.outcome (() => Sql.Stepping.closing closed rest)) {
        world = { now, kept = [start], way },
        used = True
      }).Keeps rule ends

--| For [`Sql.Within.regroup`]: a program whose first two parts are one.
def Sql.Within.grouped (prog: () → {Sql db, Fail, Throw r} a) (first: a → {Sql db, Fail, Throw r} b)
    (second: b → {Sql db, Fail, Throw r} c) ():
    {Sql db, Fail, Throw r} c :=
  let made := (let x := prog (); first x)
  second made

--| For [`Sql.Within.regroup`]: the same three parts, one after another.
def Sql.Within.flat (prog: () → {Sql db, Fail, Throw r} a) (first: a → {Sql db, Fail, Throw r} b)
    (second: b → {Sql db, Fail, Throw r} c) ():
    {Sql db, Fail, Throw r} c :=
  let x := prog ()
  second (first x)

--| For the laws below: what holds of a program holds of it with its first two
--| parts taken as one. A loop's first turn and its others are such parts.
theorem Sql.Within.regroup ∀ (prog: () → {Sql db, Fail, Throw r} a) (first: a → {Sql db, Fail, Throw r} b)
    (second: b → {Sql db, Fail, Throw r} c)
    (holds: (() → {Sql db, Fail, Throw r} c) → Prop) (was: holds (Sql.Within.flat prog first second)):
    holds (Sql.Within.grouped prog first second) :=
  let same: Sql.Within.grouped prog first second = Sql.Within.flat prog first second :=
    Quot.funext _ _ _ _ (_ => Effect.bindAssoc _ _ _)
  Eq.subst holds same.flipped was

--| **A loop that adds a row for each element, inside a transaction**, in a
--| program `next (xs.map step)`. `step` is one turn of it, written in any way:
--| it saves `add one` and answers what `answer` makes of the number, or ends
--| the transaction.
--|
--| `each` says so, and is proved by a `match` on what the model answers one
--| add: of a saved one it is what `each` is given, and of a refused one it is
--| what is true where the transaction began.
--|
--|     (one now way rest saved =>
--|       match ran: (newLine order one).onModel way now with
--|         | Err _ => before
--|         | Ok (id, after) => saved id after (Sql.Add.onModelSaved _ way now after id ran))
--|
--| `saved` is the rest of the proof, after the loop: all the adds were saved
--| ([`Sql.Table.addEachSaved`] is what that says of the table). Unlike
--| [`Sql.Steps.map`] it keeps hold of the state: each add is done to what the
--| one before left, so what was true before the loop can be used after it.
--|
--| Proof idea: induction on the list; the turns not done yet are the rest of
--| the first.
theorem Sql.Within.mapAdds ∀ [rule: db → Prop] [ends: db → Result (Result a r) Text → Prop] [closed: Sql.Closed]
    [start: db] (add: x → Sql.Add db) (step: x → {Sql db, Fail, Throw r} b) (answer: Nat → b)
    (each: ∀ (one: x) (now: db) (way: Sql.Way) (rest: b → {Sql db, Fail, Throw r} a) => (∀ (key: Nat) (after: db) =>
      (add one).Allows now (Ok (key, after))
        → Sql.Within rule ends closed start after way.next (() => rest (answer key)))
      → Sql.Within rule ends closed start now way (() => rest (step one)))
    (xs: List x) (now: db) (way: Sql.Way) (next: List b → {Sql db, Fail, Throw r} a)
    (saved: ∀ (keys: List Nat) (after: db) (later: Sql.Way) => Sql.Add.AllowsAll (xs.map add) now (Ok (keys, after))
      → Sql.Within rule ends closed start after later (() => next (keys.map answer))):
    Sql.Within rule ends closed start now way (() => next (xs.map step)) :=
  match xs with
    | [] => saved [] now way (byComputing, byComputing)
    | [one, ..others] =>
      Sql.Within.regroup
        (() => step one)
        (first => [first, ..others.map step])
        next
        (Sql.Within rule ends closed start now way)
        (each one now way (first => next [first, ..others.map step]) (key middle was =>
          Sql.Within.regroup
            (() => others.map step)
            (all => [answer key, ..all])
            next
            (Sql.Within rule ends closed start middle way.next)
            (Sql.Within.mapAdds add step answer each others middle way.next
              (all => next [answer key, ..all])
              (keys after later allowed => saved [key, ..keys] after later (middle, was, allowed)))))

--| [`Sql.Within.mapAdds`] for a loop that answers nothing,
--| `xs.forEach step` and then `next`.
theorem Sql.Within.forEachAdds ∀ [rule: db → Prop] [ends: db → Result (Result a r) Text → Prop] [closed: Sql.Closed]
    [start: db] (add: x → Sql.Add db) (step: x → {Sql db, Fail, Throw r} ())
    (each: ∀ (one: x) (now: db) (way: Sql.Way) (rest: () → {Sql db, Fail, Throw r} a) => (∀ (key: Nat) (after: db) =>
      (add one).Allows now (Ok (key, after)) → Sql.Within rule ends closed start after way.next rest)
      → Sql.Within rule ends closed start now way (() => rest (step one)))
    (xs: List x) (now: db) (way: Sql.Way) (next: () → {Sql db, Fail, Throw r} a)
    (saved: ∀ (keys: List Nat) (after: db) (later: Sql.Way) => Sql.Add.AllowsAll (xs.map add) now (Ok (keys, after))
      → Sql.Within rule ends closed start after later next):
    Sql.Within rule ends closed start now way (() => next (xs.forEach step)) :=
  match xs with
    | [] => saved [] now way (byComputing, byComputing)
    | [one, ..others] =>
      Sql.Within.regroup
        (() => step one)
        (_ => others.forEach step)
        next
        (Sql.Within rule ends closed start now way)
        (each one now way (_ => next (others.forEach step)) (key middle was =>
          Sql.Within.forEachAdds add step each others middle way.next next (keys after later allowed =>
            saved [key, ..keys] after later (middle, was, allowed))))

--| What adding a row for each of `xs` did to a table and the numbers it was
--| given: a number for each, no two alike, none of them a row's before, and
--| the model as it was but for the new rows, which are put in front of the
--| table's one after another, so the last is first.
type Sql.Table.AddedEach (db: Type) (row: Type) (x: Type) (table: Sql.Table db row) (column: Sql.Column row Nat)
    (make: x → Nat → row) (xs: List x) (state after: db) (keys: List Nat): Prop = {
  many: keys.length = xs.length,
  distinct: List.Distinct keys,
  unused: ∀ (key ∈ keys) => ∀ (r ∈ table.rows state) => column.get r ≠ key,
  left: after
    = table.put state ((xs.zipWith keys (one key => column.put (make one 0) key)).reverseOnto (table.rows state))
}

--| **What it says that a list of adds was saved**, of `table.add` for each of
--| `xs`. The first four proofs are about the table and are `byComputing` for
--| one that is written out: which column the database numbers, that this
--| column reads what was put in it, that the last rows put are those that
--| count, and that putting back a table's own rows changes nothing.
theorem Sql.Table.addEachSaved ∀ (table: Sql.Table db row) (column: Sql.Column row Nat) (make: x → Nat → row)
    (declared: table.made = Some column)
    (readsBack: ∀ (r: row) (key: Nat) => column.get (column.put r key) = key)
    (replaces: ∀ (state: db) (old new: List row) => table.put (table.put state old) new = table.put state new)
    (same: ∀ (state: db) => table.put state (table.rows state) = state)
    (xs: List x) (state after: db) (keys: List Nat)
    (allowed: Sql.Add.AllowsAll (xs.map (one => table.add (make one))) state (Ok (keys, after))):
    Sql.Table.AddedEach db row x table column make xs state after keys :=
  match xs with
    | [] => {
      many = (rewrite allowed.left),
      distinct = (rewrite allowed.left then Trivial),
      unused = (rewrite allowed.left then (key none => Void.impossible none)),
      left = (rewrite allowed.left, allowed.right, same state)
    }
    | [one, ..others] =>
      match keys with
        | [key, ..later] =>
          let (middle, first, more) := allowed
          let made: Sql.Made db row := { table, column }
          let saved: (made.insert (make one)).Allows state (Ok (key, middle)) := rewrite declared at first then first
          let (fresh, is, _) := made.insertSaved (make one) state middle key saved
          let rows := made.insertRows (make one) state middle key saved
          let new := column.put (make one 0) key
          let rest :=
            Sql.Table.addEachSaved table column make declared readsBack replaces same others middle after later more
          {
            many = Eq.cong Succ rest.many,
            distinct = (
              (again => rest.unused key again new (rewrite rows then Inl byComputing) (readsBack (make one 0) key)),
              rest.distinct
            ),
            unused = (other member r there =>
              match member with
                | Inl isKey => rewrite <- isKey then made.insertNew (make one) state middle key saved r there
                | Inr old => rest.unused other old r (rewrite rows then Inr there)),
            left = Eq.trans rest.left (rewrite rows, is then replaces state _ _)
          }

--| What [`Sql.Table.addEachSaved`] asks of a table and its number's column.
--| [`Sql.Table.Numbered`] says it of a table.
type Sql.Table.Numbers (db: Type) (row: Type) (made: Option (Sql.Column row Nat)) (column: Sql.Column row Nat)
    (read: row → Nat → Nat) (twice once: db → List row → List row → db) (again: db → db): Prop = {
  declared: made = Some column,
  readsBack: ∀ (r: row) (key: Nat) => read r key = key,
  replaces: ∀ (state: db) (old new: List row) => twice state old new = once state old new,
  same: ∀ (state: db) => again state = state
}

--| Finds [`Sql.Table.Numbers`] of a table that is written out, by computing.
instance Sql.Table.decNumbers [column: Sql.Column row Nat] [put: db → List row → List row → db]:
    Decidable (Sql.Table.Numbers db row (Some column) column (r key => key) put put (state => state)) :=
  {
    holds = True,
    sound = yes =>
      {
        declared = byComputing,
        readsBack = r key => byComputing,
        replaces = state old new => byComputing,
        same = state => byComputing
      },
    complete = given => byComputing
  }

--| That the database makes the numbers in this column of the table
--| (`.withMade`), and that a row and the model give back what was put in them.
--| Found by itself for a table that is written out.
def Sql.Table.Numbered (table: Sql.Table db row) (of: FieldOf row Nat): Prop :=
  Sql.Table.Numbers db row table.made
    (Sql.column of)
    (r key => of.get (of.put r key))
    (state old new => table.put (table.put state old) new)
    (state old new => table.put state new)
    (state => table.put state (table.rows state))

--| [`Sql.Table.addEachSaved`] for a table that is written out, where the four
--| facts about it are found: `Lines.table.addedEach .id (lineOf order) allowed`.
theorem Sql.Table.addedEach ∀ [xs: List x] [state after: db] [keys: List Nat] (table: Sql.Table db row)
    (of: FieldOf row Nat) (make: x → Nat → row)
    [auto facts: Sql.Table.Numbered table of]
    (allowed: Sql.Add.AllowsAll (xs.map (one => table.add (make one))) state (Ok (keys, after))):
    Sql.Table.AddedEach db row x table (Sql.column of) make xs state after keys :=
  table.addEachSaved
    (Sql.column of)
    make
    facts.declared
    facts.readsBack
    facts.replaces
    facts.same
    xs
    state
    after
    keys
    allowed

--| **The number that an add makes is a new number**: no row of the table had
--| it. `of` is the column that the database numbers, and `saved` what a proof
--| about an add has, as `ran` or `done`, once it is known that it was saved:
--|
--|   import Std (List, Nat, Result, Sql, Text)
--|
--|   @[sql]
--|   type Shelf = { id: Nat, name: Text }
--|
--|   type House = { shelves: List Shelf }
--|
--|   def Shelves.table: Sql.Table House Shelf := Sql.table .shelves (key := .id) |> .withMade .id
--|
--|   def newShelf (name: Text): Sql.Add House := Shelves.table.add (id => { id, name })
--|
--|   theorem shelfIsNew ∀ (house after: House) (name: Text) (id: Nat)
--|       (done: (newShelf name).Allows house (Ok (id, after))):
--|       ∀ (shelf ∈ house.shelves) => shelf.id ≠ id :=
--|     Shelves.table.addNewNumber .id done
--|
--| With the table's references ([`Sql.Table.pointsAt`]) nothing refers to the
--| new row yet: a shelf that was just added is empty.
theorem Sql.Table.addNewNumber ∀ [state after: db] [make: Nat → row] [key: Nat]
    (table: Sql.Table db row) (of: FieldOf row Nat)
    [auto facts: Sql.Table.Numbered table of] (saved: (table.add make).Allows state (Ok (key, after))):
    ∀ (r ∈ table.rows state) => of.get r ≠ key :=
  let made: Sql.Made db row := { table, column = Sql.column of }
  let allowed: (made.insert make).Allows state (Ok (key, after)) := rewrite facts.declared at saved then saved
  made.insertNew make state after key allowed

--| **A loop that adds a row to a table for each element, inside a
--| transaction**, and what it then did to the table. It is
--| [`Sql.Within.forEachAdds`] and [`Sql.Table.addEachSaved`] in one, for a
--| handler that saves a row and its children:
--|
--|     Lines.table.forEachAdded .id (lineOf order) _
--|       (one now way rest goesOn =>
--|         match ran: (newLine order one).onModel way now with
--|           | Err _ => before
--|           | Ok (id, next) => goesOn id next ran)
--|       asked middle way.next (_ => order)
--|       (keys after later allowed added => …)
--|
--| `of` is the column of the number the database makes, `make` the row for an
--| element and its number, and `step` one turn as the handler writes it. `each`
--| is a `match` on what the model answers the add of one turn, and is handed
--| `goesOn` for a saved one. The last is the end of the proof: `allowed` says
--| that every add was saved, which [`Sql.Table.Keeps.addEach`] asks, and `added`
--| is the [`Sql.Table.AddedEach`], whose `left` says what `after` is.
theorem Sql.Table.forEachAdded ∀ [rule: db → Prop] [ends: db → Result (Result a e) Text → Prop] [closed: Sql.Closed]
    [start: db] (table: Sql.Table db row) (of: FieldOf row Nat) (make: x → Nat → row)
    [auto facts: Sql.Table.Numbered table of] (step: x → {Sql db, Fail, Throw e} ())
    (each: ∀ (one: x) (now: db) (way: Sql.Way) (rest: () → {Sql db, Fail, Throw e} a) => (∀ (key: Nat) (after: db) =>
      (table.add (make one)).onModel way now = Ok (key, after) → Sql.Within rule ends closed start after way.next rest)
      → Sql.Within rule ends closed start now way (() => rest (step one)))
    (xs: List x) (now: db) (way: Sql.Way) (next: () → {Sql db, Fail, Throw e} a)
    (saved: ∀ (keys: List Nat) (after: db) (later: Sql.Way) => Sql.Add.AllowsAll
      (xs.map (one => table.add (make one)))
      now
      (Ok (keys, after))
      → Sql.Table.AddedEach db row x table (Sql.column of) make xs now after keys
      → Sql.Within rule ends closed start after later next):
    Sql.Within rule ends closed start now way (() => next (xs.forEach step)) :=
  Sql.Within.forEachAdds
    (table.add ∘ make)
    step
    (one now way rest goesOn =>
      each one now way rest (key after ran => goesOn key after (Sql.Add.onModelSaved _ way now after key ran)))
    xs
    now
    way
    next
    (keys after later allowed => saved keys after later allowed (table.addedEach of make allowed))

--| What is true of a table's rows and of every new one is true of its rows
--| after the adds. `rows` are the table's before.
theorem Sql.Table.addedEvery ∀ (holds: row → Prop) (new: x → Nat → row) (xs: List x) (keys: List Nat) (rows: List row)
    (old: ∀ (r ∈ rows) => holds r) (each: ∀ (one ∈ xs) => ∀ (key: Nat) => holds (new one key)):
    ∀ (r ∈ (xs.zipWith keys new).reverseOnto rows) => holds r :=
  match xs, keys with
    | [], _ => old
    | [_, .._], [] => old
    | [one, ..others], [key, ..later] =>
      Sql.Table.addedEvery holds new others later
        [new one key, ..rows]
        (r member =>
          match member with
            | Inl isNew => rewrite <- isNew then each one (Inl byComputing) key
            | Inr was => old r was)
        (other member => each other (Inr member))

--| Saves the add and answers its number, or throws what `refused` makes of
--| the clash: one turn of a loop of adds. In a transaction
--| `adds.map (.saveOr refused)` saves them all or none
--| ([`Sql.Add.savedEach`]).
def Sql.Add.saveOr (add: Sql.Add db) (refused: Sql.Clash → r): {Sql db, Fail, Throw r} Nat :=
  add.save.mapError refused |> .orThrow

--| For [`Sql.Add.savedEach`]: the one piece a transaction of adds is, by what
--| came of them.
def Sql.Add.pieceOfEach (start: db) (refused: Sql.Clash → r) (next: List Nat → a):
    (came: Result (List Nat, db) Sql.Clash) → Sql.Pieces db (Result (Result a r) Text)
  | Ok (keys, after) => Last after (Ok (Ok (next keys)))
  | Err clash => Last start (Ok (Err (refused clash)))

--| For the proof of [`Sql.Add.savedEach`], from the middle of the transaction:
--| induction on the adds.
theorem Sql.Add.savedEachFrom ∀ (closed: Sql.Closed) (refused: Sql.Clash → r) (next: List Nat → a) (start: db)
    (adds: List (Sql.Add db)) (way: Sql.Way) (now: db):
    Sql.piecesFrom (Sql.outcome (() => Sql.Stepping.closing closed (() => next (adds.map (.saveOr refused))))) {
      world = { now, kept = [start], way },
      used = True
    }
      = Sql.Add.pieceOfEach start refused next (Sql.Add.allOnModel adds way now) :=
  match adds with
    | [] => byComputing
    | [add, ..rest] =>
      Sql.Within.regroup
        (() => add.saveOr refused)
        (key => [key, ..rest.map (.saveOr refused)])
        (keys => next keys)
        (prog =>
          Sql.piecesFrom (Sql.outcome (() => Sql.Stepping.closing closed prog)) {
            world = { now, kept = [start], way },
            used = True
          }
            = Sql.Add.pieceOfEach start refused next (Sql.Add.allOnModel [add, ..rest] way now))
        (match ran: add.onModel way now with
          | Err clash => byComputing
          | Ok (key, middle) =>
            let later := Sql.Add.savedEachFrom closed refused (keys => next [key, ..keys]) start rest way.next middle
            Sql.Within.regroup
              (() => rest.map (.saveOr refused))
              (keys => [key, ..keys])
              (keys => next keys)
              (prog =>
                Sql.piecesFrom (Sql.outcome (() => Sql.Stepping.closing closed prog)) {
                  world = { now = middle, kept = [start], way = way.next },
                  used = True
                }
                  = Sql.Add.pieceOfEach start refused next
                    ((Sql.Add.allOnModel rest way.next middle).map (saved => ([key, ..saved.fst], saved.snd))))
              (Eq.trans later
                (match others: Sql.Add.allOnModel rest way.next middle with
                  | Ok _ => byComputing
                  | Err _ => byComputing)))

--| **A list of adds in a transaction is saved whole or not at all.** It is one
--| piece, so nobody else comes between. If the model saves every add, it leaves
--| the state after the last and answers the numbers in order. At the first
--| refusal it throws what `refused` makes of that clash, and the state is the
--| one it began with. What a handler of this shape does to a rule is then a
--| `match` on [`Sql.Add.allOnModel`].
theorem Sql.Add.savedEach ∀ (adds: List (Sql.Add db)) (refused: Sql.Clash → r) (way: Sql.Way) (state: db):
    Sql.pieces way (Sql.outcome (() => Sql.transaction (() => adds.map (.saveOr refused)))) state
      = Sql.Add.pieceOfEach state refused (keys => keys) (Sql.Add.allOnModel adds way state) :=
  match Sql.Closed.aroundIs with
    | Witness closed same =>
      let whole: () → {Sql db, Fail, Throw r} List Nat := () => adds.map (.saveOr refused)
      let ends: Sql.Within.grouped whole (keys => keys) (keys => keys) = whole :=
        Quot.funext _ _ _ _ (_ => Eq.trans (Effect.bindDone _) (Effect.bindDone _))
      rewrite same then
        Eq.subst
          (prog =>
            Sql.piecesFrom (Sql.outcome (() => Sql.Stepping.closing closed prog)) {
              world = { now = state, kept = [state], way },
              used = True
            }
              = Sql.Add.pieceOfEach state refused (keys => keys) (Sql.Add.allOnModel adds way state))
          ends
          (Sql.Within.regroup whole
            (keys => keys)
            (keys => keys)
            (prog =>
              Sql.piecesFrom (Sql.outcome (() => Sql.Stepping.closing closed prog)) {
                world = { now = state, kept = [state], way },
                used = True
              }
                = Sql.Add.pieceOfEach state refused (keys => keys) (Sql.Add.allOnModel adds way state))
            (Sql.Add.savedEachFrom closed refused (keys => keys) state adds way state))
