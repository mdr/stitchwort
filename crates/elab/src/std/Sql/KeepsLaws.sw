import Sql.Pieces (Last, Then, Stuck)
import Sql.Turn (Arrives, GoesOn, Stops)
import Sql.Way (Kept, Reversed)

-- From one request to a service: the laws of `Sql.keeps`, and the tests of
-- how a program is cut into pieces. A file of its own, so that programs
-- using `Sql` don't check these proofs. docs/proposals/outside-a-transaction.md.

--| For the proof of [`Sql.everyMixtureKeeps`]: what is true of a mixture
--| after every turn. The rule holds now, every request not finished keeps
--| it from here on, and every answer given ended as it should.
def Sql.Mixture.Sound (mixture: Sql.Mixture request db a) (rule: db → Prop) (ends: request → db → a → Prop): Prop :=
  rule mixture.now
    ∧ (∀ (one ∈ mixture.open) => ∀ (now: db) => rule now → (one.next now).Keeps rule (ends one.asked))
    ∧ ∀ (one ∈ mixture.answered) => ends one.asked one.left one.answer

--| One turn keeps a mixture sound. Proof idea: a request that goes on finds
--| a state that keeps the rule, which is all it asked of the gap before; the
--| piece it does leaves the rule kept, which is all the others ask.
theorem Sql.Mixture.turnSound ∀ (mixture: Sql.Mixture request db a) (rule: db → Prop) (ends: request → db → a → Prop)
    (serve: request → () → {Sql db} a) (turn: Sql.Turn request)
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) => rule now
      → (Sql.pieces way (serve asked) now).Keeps rule (ends asked))
    (within: ∀ (asked: request) (left: db) (answer: a) => ends asked left answer → rule left)
    (sound: mixture.Sound rule ends):
    (mixture.turn serve turn).Sound rule ends :=
  let (ruled, waiting, answered) := sound
  match turn with
    | Arrives asked way => (
      ruled,
      (one member =>
        match List.memAppend _ mixture.open _ member with
          | Inl old => waiting one old
          | Inr (Inl new) => rewrite <- new then each asked way
          | Inr (Inr none) => Void.impossible none),
      answered
    )
    | Stops place => (
      ruled,
      (one member =>
        match List.memAppend _ (mixture.open.take place) _ member with
          | Inl early => waiting one (List.memTake _ _ _ early)
          | Inr late => waiting one (List.memDrop _ _ _ late)),
      answered
    )
    | GoesOn place =>
      match at: mixture.open.drop place with
        | [] => sound
        | [{ asked, next }, ..later] =>
          let inEarlier := (one member => waiting one (List.memTake mixture.open one place member))
          let inLater: ∀ (one ∈ later) => one ∈ mixture.open := one member =>
            List.memDrop mixture.open one place (rewrite at then Inr member)
          let kept :=
            waiting
              { asked, next }
              (List.memDrop mixture.open _ place (rewrite at then Inl byComputing))
              mixture.now
              ruled
          match next mixture.now with
            | Last left answer => (
              within asked left answer kept,
              (one member =>
                match List.memAppend _ (mixture.open.take place) _ member with
                  | Inl early => inEarlier one early
                  | Inr late => waiting one (inLater one late)),
              (one member =>
                match member with
                  | Inl new => rewrite <- new then kept
                  | Inr old => answered one old)
            )
            | Then left rest =>
              let (after, goesOn) := kept
              (
                after,
                (one member =>
                  match List.memAppend _ (mixture.open.take place) _ member with
                    | Inl early => inEarlier one early
                    | Inr (Inl new) => rewrite <- new then goesOn
                    | Inr (Inr late) => waiting one (inLater one late)),
                answered
              )

--| Any number of turns keep a mixture sound.
theorem Sql.Mixture.turnsSound ∀ (turns: List (Sql.Turn request)) (mixture: Sql.Mixture request db a) (rule: db → Prop)
    (ends: request → db → a → Prop) (serve: request → () → {Sql db} a)
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) => rule now
      → (Sql.pieces way (serve asked) now).Keeps rule (ends asked))
    (within: ∀ (asked: request) (left: db) (answer: a) => ends asked left answer → rule left)
    (sound: mixture.Sound rule ends):
    (turns.foldLeft mixture (mixture turn => mixture.turn serve turn)).Sound rule ends :=
  match turns with
    | [] => sound
    | [turn, ..rest] =>
      Sql.Mixture.turnsSound rest
        (mixture.turn serve turn)
        rule
        ends
        serve
        each
        within
        (mixture.turnSound rule ends serve turn each within sound)

--| **If each request keeps the rule, every mixture of requests does.**
--|
--| `serve` is what the service does for a request, and `each` is the
--| theorem about one request: from any state that keeps the rule, either
--| way round, [`Sql.keeps`]. Then after any list of turns ([`Sql.mixed`])
--| the rule holds: any number of requests, their pieces in any order, any
--| of them stopped at any gap and never finished. Since it holds for every
--| list of turns, it holds at every moment on the way too.
--|
--| "Every request" is every value of `request`. Another program that
--| writes the same tables is covered only if what it does is among them,
--| or it is known by other means to keep the rule.
theorem Sql.everyMixtureKeeps ∀ (rule: db → Prop) (serve: request → () → {Sql db} a) (start: db)
    (turns: List (Sql.Turn request))
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) => rule now → Sql.keeps rule now way (serve asked))
    (before: rule start):
    rule (Sql.mixed serve start turns).now :=
  let (ruled, _) :=
    Sql.Mixture.turnsSound turns
      { now = start, open = [], answered = [] }
      rule
      (_ left _ => rule left)
      serve
      each
      (asked left answer ruled => ruled)
      (before, (one none => Void.impossible none), (one none => Void.impossible none))
  ruled

--| [`Sql.everyMixtureKeeps`] for [`Sql.keepsAnswering`]: after any mixture
--| of requests the rule holds, and so did `holds`, for every request
--| answered, of the answer and the state its own last piece left. `holds`
--| may speak of the request.
theorem Sql.everyMixtureAnswers ∀ (rule: db → Prop) (holds: request → db → a → Prop) (serve: request → () → {Sql db} a)
    (start: db) (turns: List (Sql.Turn request))
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) => rule now
      → Sql.keepsAnswering rule (holds asked) now way (serve asked)) (before: rule start):
    rule (Sql.mixed serve start turns).now
      ∧ ∀ (one ∈ (Sql.mixed serve start turns).answered) => holds one.asked one.left one.answer :=
  let (ruled, _, answered) :=
    Sql.Mixture.turnsSound turns
      { now = start, open = [], answered = [] }
      rule
      (asked left answer => rule left ∧ holds asked left answer)
      serve
      each
      (asked left answer both => both.left)
      (before, (one none => Void.impossible none), (one none => Void.impossible none))
  (ruled, (one member => (answered one member).right))

--| No rule is kept, as far as [`Sql.keeps`] can say, by a program that
--| fetches an SQL text with no meaning: not even the rule that asks
--| nothing.
theorem Sql.Checked.fetchKeepsNothing ∀ [schema: Sql.Schema]
    (checked: Sql.Checked schema input row)
    (values: input) (rule: db → Prop) (start: db) (way: Sql.Way):
    ¬(Sql.keeps rule start way (() => Fail.toResult (() => checked.fetch values))) :=
  (left: Sql.NeedsMeaning checked.written.text) => match left with | ()

--| For this library's tests: the states a program leaves at its gaps and
--| at its end, and its answer, when nobody else uses the database. `None`
--| if it asks for an SQL text with no meaning.
def Sql.Pieces.alone (pieces: Sql.Pieces db a): (List db, Option a) := match pieces with
  | Last left answer => ([left], Some answer)
  | Stuck _ => ([], None)
  | Then left rest =>
    let (lefts, answer) := (rest left).alone
    ([left, ..lefts], answer)

--| For this library's tests: adds the pair 1, then the pair 2, with no
--| transaction round them.
def Sql.Example.addTwo (): {Sql (List Sql.Example.Pair), Fail} () :=
  Sql.Example.add 1
  Sql.Example.add 2

--| For this library's tests: how many pairs there are, asked twice.
def Sql.Example.countTwice (): {Sql (List Sql.Example.Pair), Fail} (Nat, Nat) :=
  ((Sql.Example.table.all.total Sql.count).fetch, (Sql.Example.table.all.total Sql.count).fetch)

test "Sql.pieces: one operation is one piece, and so is one transaction, with others inside it or refused" :=
  ((Sql.pieces Kept (() => Fail.toResult (() => Sql.Example.add 1))) []).alone
    == ([[{ a = 1, b = None }]], Some (Ok ()))
    ∧ ((Sql.pieces Kept (() => Fail.toResult (() => Throw.toResult Sql.Example.nested))) []).alone
      == ([[{ a = 3, b = None }, { a = 1, b = None }]], Some (Ok (Ok (Err "no"))))
    ∧ ((Sql.pieces Kept (() =>
          Fail.toResult (() =>
            Throw.toResult (() => Sql.Example.saveThenRefuse (Sql.Example.table.insert { a = 1, b = None })))))
        []).alone
      == ([[]], Some (Ok (Err "no")))

test "Sql.pieces: two operations are two pieces, and so are an operation and a transaction" :=
  ((Sql.pieces Kept (() => Fail.toResult Sql.Example.addTwo)) []).alone.fst.map .length == [1, 2]
    ∧ ((Sql.pieces Kept (() =>
              Fail.toResult (() =>
                Sql.Example.add 7
                Throw.toResult Sql.Example.nested))) []).alone.fst.map .length
      == [1, 3]

test "Sql.pieces: with nobody else about, a program comes to what it does on the model" :=
  let same: Sql.Way → (() → {Sql (List Sql.Example.Pair)} Result () Text) → Bool := way prog =>
    let (lefts, answer) := (Sql.pieces way prog []).alone
    let (left, onModel) := Sql.onModel [] way prog
    lefts.last == Some left ∧ answer == Some onModel
  same Kept (() => Fail.toResult Sql.Example.addTwo)
    ∧ same Reversed (() => Fail.toResult Sql.Example.addTwo)
    ∧ same Kept (() => Ok ())

test "Sql.mixed: a request between the two pieces of another, and one stopped after its first" :=
  let serve: Nat → () → {Sql (List Sql.Example.Pair)} Result (Nat, Nat) Text :=
    (match
      | 0 => () => Fail.toResult Sql.Example.countTwice
      | _ => () =>
        Fail.toResult (() =>
          Sql.Example.addTwo ()
          (0, 0)))
  let after := Sql.mixed serve [] [Arrives 0 Kept, Arrives 1 Kept, GoesOn 0, GoesOn 1, GoesOn 0, Stops 0, GoesOn 5]
  after.now == [{ a = 1, b = None }]
    ∧ after.open.length == 0
    ∧ after.answered.map (one => (one.asked, one.answer)) == [(0, Ok (0, 1))]
