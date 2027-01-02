import Sql.Answer (Known, Broken)
import Sql.Attempts (Last, Then, OrEnds, OrGoesOn)
import Sql.Attempts.Next (Over, Onwards)
import Sql.Attempts.Turn (Arrives, GoesOn, Fails, Lands, Stops)
import Sql.Way (Kept)

-- From one request to a service whose database may fail: the laws of
-- `Sql.keepsThroughFailures`. A file of its own, so that programs using
-- `Sql` don't check these proofs. docs/proposals/outside-a-transaction.md, §6.

--| For the proofs here: what is known of a program that has just done a
--| piece and is to do `on`. If it is over, `ends` holds of its answer; if
--| not, it keeps the rule from any state that does.
def Sql.Attempts.Next.Keeps (on: Sql.Attempts.Next db a) (rule: db → Prop) (left: db)
    (ends: db → a → Prop) (endsFailed: Prop → a → Prop):
    Prop :=
  match on with
    | Over answer => ends left answer
    | Onwards rest => ∀ (now: db) (why: Text) => rule now → (rest now why).Keeps rule ends endsFailed

--| A piece that goes well leaves the rule kept.
theorem Sql.Attempts.wentKeeps ∀ (attempts: Sql.Attempts db a) (now: db) (rule: db → Prop) (ends: db → a → Prop)
    (endsFailed: Prop → a → Prop) (within: ∀ (left: db) (answer: a) => ends left answer → rule left)
    (alsoWell: ∀ (well: Prop) (answer: a) => endsFailed well answer → well) (kept: attempts.Keeps rule ends endsFailed):
    rule (attempts.went now).fst ∧ (attempts.went now).snd.Keeps rule (attempts.went now).fst ends endsFailed :=
  match attempts with
    | Last left answer => (within left answer kept, kept)
    | Then left rest => kept
    | OrEnds well answer => well.wentKeeps now rule ends endsFailed within alsoWell (alsoWell _ answer kept)
    | OrGoesOn well rest => well.wentKeeps now rule ends endsFailed within alsoWell kept.left

--| After a piece that fails, from a state that keeps the rule.
theorem Sql.Attempts.failedKeeps ∀ (attempts: Sql.Attempts db a) (rule: db → Prop) (ends: db → a → Prop)
    (endsFailed: Prop → a → Prop) (now: db) (on: Sql.Attempts.Next db a)
    (alsoEnds: ∀ (well: Prop) (answer: a) => endsFailed well answer → rule now → ends now answer)
    (ruled: rule now) (kept: attempts.Keeps rule ends endsFailed)
    (failed: attempts.failed = Some on):
    on.Keeps rule now ends endsFailed :=
  match attempts with
    | OrEnds well answer => rewrite <- Option.someInjective failed then alsoEnds _ answer kept ruled
    | OrGoesOn well rest => rewrite <- Option.someInjective failed then kept.right

--| What is true of a mixture after every turn: the rule holds now, every
--| request not finished keeps it from here on, every failed piece would
--| keep it if it landed, and every answer given ended as it should.
def Sql.Attempts.Mixture.Sound (mixture: Sql.Attempts.Mixture request db a) (rule: db → Prop)
    (ends: request → db → a → Prop) (endsFailed: request → Prop → a → Prop):
    Prop :=
  rule mixture.now
    ∧ (∀ (one ∈ mixture.open) => ∀ (now: db) (why: Text) => rule now
      → (one.next now why).Keeps rule (ends one.asked) (endsFailed one.asked))
    ∧ (∀ (piece ∈ mixture.lost) => ∀ (now: db) (why: Text) => rule now → rule ((piece now why).went now).fst)
    ∧ ∀ (one ∈ mixture.answered) => ends one.asked one.left one.answer

--| A mixture stays sound when one of its requests has done a piece that
--| left `now`.
theorem Sql.Attempts.Mixture.afterSound ∀ (mixture: Sql.Attempts.Mixture request db a) (rule: db → Prop)
    (ends: request → db → a → Prop) (endsFailed: request → Prop → a → Prop) (place: Nat) (asked: request) (now: db)
    (on: Sql.Attempts.Next db a) (sound: mixture.Sound rule ends endsFailed)
    (ruled: rule now) (kept: on.Keeps rule now (ends asked) (endsFailed asked)):
    (mixture.after place asked now on).Sound rule ends endsFailed :=
  let (_, waiting, landing, answered) := sound
  match on with
    | Over answer => (
      ruled,
      (one member =>
        match List.memAppendElim _ (mixture.open.take place) _ member with
          | Inl early => waiting one (List.memTake _ _ _ early)
          | Inr late => waiting one (List.memDrop _ _ _ late)),
      landing,
      (one member =>
        match member with
          | Inl new => rewrite <- new then kept
          | Inr old => answered one old)
    )
    | Onwards rest => (
      ruled,
      (one member =>
        match List.memAppendElim _ (mixture.open.take place) _ member with
          | Inl early => waiting one (List.memTake _ _ _ early)
          | Inr (Inl new) => rewrite <- new then kept
          | Inr (Inr late) => waiting one (List.memDrop _ _ _ late)),
      landing,
      answered
    )

--| One turn keeps a mixture sound. Proof idea: as for
--| [`Sql.Mixture.turnSound`]; and a piece that failed was, like any piece,
--| proved from every state that keeps the rule, so it keeps it whenever it
--| lands.
theorem Sql.Attempts.Mixture.turnSound ∀ (mixture: Sql.Attempts.Mixture request db a) (rule: db → Prop)
    (ends: request → db → a → Prop) (endsFailed: request → Prop → a → Prop) (serve: request → () → {Sql db} a)
    (turn: Sql.Attempts.Turn request)
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) (why: Text) => rule now
      → (Sql.attempts way (serve asked) now why).Keeps rule (ends asked) (endsFailed asked))
    (within: ∀ (asked: request) (left: db) (answer: a) => ends asked left answer → rule left)
    (alsoWell: ∀ (asked: request) (well: Prop) (answer: a) => endsFailed asked well answer → well)
    (alsoEnds: ∀ (asked: request) (left: db) (well: Prop) (answer: a) => endsFailed asked well answer
      → rule left
      → ends asked left answer) (sound: mixture.Sound rule ends endsFailed):
    (mixture.turn serve turn).Sound rule ends endsFailed :=
  let (ruled, waiting, landing, answered) := sound
  match turn with
    | Arrives asked way => (
      ruled,
      (one member =>
        match List.memAppendElim _ mixture.open _ member with
          | Inl old => waiting one old
          | Inr (Inl new) => rewrite <- new then each asked way
          | Inr (Inr none) => Void.impossible none),
      landing,
      answered
    )
    | Stops place => (
      ruled,
      (one member =>
        match List.memAppendElim _ (mixture.open.take place) _ member with
          | Inl early => waiting one (List.memTake _ _ _ early)
          | Inr late => waiting one (List.memDrop _ _ _ late)),
      landing,
      answered
    )
    | GoesOn place =>
      match at: mixture.open.drop place with
        | [] => sound
        | [{ asked, next }, ..later] =>
          let kept :=
            waiting
              { asked, next }
              (List.memDrop mixture.open _ place (rewrite at then Inl byComputing))
              mixture.now
              ""
              ruled
          let (left, onwards) :=
            (next mixture.now "").wentKeeps mixture.now rule
              (ends asked)
              (endsFailed asked)
              (within asked)
              (alsoWell asked)
              kept
          mixture.afterSound rule ends endsFailed place asked _ _ sound left onwards
    | Fails place why =>
      match at: mixture.open.drop place with
        | [] => sound
        | [{ asked, next }, ..later] =>
          let every := waiting { asked, next } (List.memDrop mixture.open _ place (rewrite at then Inl byComputing))
          match failed: (next mixture.now why).failed with
            | None => sound
            | Some on =>
              let onwards :=
                (next mixture.now why).failedKeeps rule
                  (ends asked)
                  (endsFailed asked)
                  mixture.now
                  on
                  (alsoEnds asked mixture.now)
                  ruled
                  (every mixture.now why ruled)
                  failed
              let lands: ∀ (piece ∈ [next, ..mixture.lost]) => ∀ (now: db) (why: Text) => rule now
                → rule ((piece now why).went now).fst :=
                piece member =>
                  match member with
                    | Inl new =>
                      rewrite <- new then
                        (now why kept =>
                          ((next now why).wentKeeps now rule
                            (ends asked)
                            (endsFailed asked)
                            (within asked)
                            (alsoWell asked)
                            (every now why kept)).left)
                    | Inr old => landing piece old
              { mixture | lost = [next, ..mixture.lost] }.afterSound rule ends endsFailed place asked mixture.now on
                (ruled, waiting, lands, answered)
                ruled
                onwards
    | Lands place =>
      match at: mixture.lost.drop place with
        | [] => sound
        | [piece, ..later] => (
          landing piece (List.memDrop mixture.lost _ place (rewrite at then Inl byComputing)) mixture.now "" ruled,
          waiting,
          (one member =>
            match List.memAppendElim _ (mixture.lost.take place) _ member with
              | Inl early => landing one (List.memTake _ _ _ early)
              | Inr late => landing one (List.memDrop _ _ _ late)),
          answered
        )

--| Any number of turns keep a mixture sound.
theorem Sql.Attempts.Mixture.turnsSound ∀ (turns: List (Sql.Attempts.Turn request))
    (mixture: Sql.Attempts.Mixture request db a) (rule: db → Prop) (ends: request → db → a → Prop)
    (endsFailed: request → Prop → a → Prop) (serve: request → () → {Sql db} a)
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) (why: Text) => rule now
      → (Sql.attempts way (serve asked) now why).Keeps rule (ends asked) (endsFailed asked))
    (within: ∀ (asked: request) (left: db) (answer: a) => ends asked left answer → rule left)
    (alsoWell: ∀ (asked: request) (well: Prop) (answer: a) => endsFailed asked well answer → well)
    (alsoEnds: ∀ (asked: request) (left: db) (well: Prop) (answer: a) => endsFailed asked well answer
      → rule left
      → ends asked left answer) (sound: mixture.Sound rule ends endsFailed):
    (turns.foldLeft mixture (mixture turn => mixture.turn serve turn)).Sound rule ends endsFailed :=
  match turns with
    | [] => sound
    | [turn, ..rest] =>
      Sql.Attempts.Mixture.turnsSound rest
        (mixture.turn serve turn)
        rule
        ends
        endsFailed
        serve
        each
        within
        alsoWell
        alsoEnds
        (mixture.turnSound rule ends endsFailed serve turn each within alsoWell alsoEnds sound)

--| **If each request keeps the rule through failures, every mixture of
--| requests does, whatever fails.**
--|
--| As [`Sql.everyMixtureKeeps`], for [`Sql.keepsThroughFailures`] and
--| [`Sql.mixedWithFailures`]: any piece of any request may fail, for any
--| reason, and what it did may be saved at once, later or never.
theorem Sql.everyMixtureKeepsThroughFailures ∀ (rule: db → Prop) (serve: request → () → {Sql db} a) (start: db)
    (turns: List (Sql.Attempts.Turn request))
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) (why: Text) => rule now
      → Sql.keepsThroughFailures rule now way why (serve asked)) (before: rule start):
    rule (Sql.mixedWithFailures serve start turns).now :=
  let (ruled, _) :=
    Sql.Attempts.Mixture.turnsSound turns
      { now = start, open = [], lost = [], answered = [] }
      rule
      (_ left _ => rule left)
      (_ well _ => well)
      serve
      each
      (asked left answer ruled => ruled)
      (asked well answer kept => kept)
      (asked left well answer kept ruled => ruled)
      (
        before,
        (one none => Void.impossible none),
        (piece none => Void.impossible none),
        (one none => Void.impossible none)
      )
  ruled

--| [`Sql.everyMixtureAnswers`] for
--| [`Sql.keepsAnsweringThroughFailures`]. The state in `one.left` is the
--| one the request's last piece left, or, if that piece failed, the one
--| there when it did.
theorem Sql.everyMixtureAnswersThroughFailures ∀ (rule: db → Prop) (holds: request → db → a → Prop)
    (serve: request → () → {Sql db} a) (start: db) (turns: List (Sql.Attempts.Turn request))
    (each: ∀ (asked: request) (way: Sql.Way) (now: db) (why: Text) => rule now
      → Sql.keepsAnsweringThroughFailures rule (holds asked) now way why (serve asked)) (before: rule start):
    rule (Sql.mixedWithFailures serve start turns).now
      ∧ ∀ (one ∈ (Sql.mixedWithFailures serve start turns).answered) => holds one.asked one.left one.answer :=
  let (ruled, _, _, answered) :=
    Sql.Attempts.Mixture.turnsSound turns
      { now = start, open = [], lost = [], answered = [] }
      rule
      (asked left answer => rule left ∧ holds asked left answer)
      (asked well answer => well ∧ ∀ (left: db) => rule left → holds asked left answer)
      serve
      each
      (asked left answer both => both.left)
      (asked well answer kept => kept.left)
      (asked left well answer kept ruled => (ruled, kept.right left ruled))
      (
        before,
        (one none => Void.impossible none),
        (piece none => Void.impossible none),
        (one none => Void.impossible none)
      )
  (ruled, (one member => (answered one member).right))

--| [`Sql.Pieces.Keeps.weaken`] for pieces that may fail: what holds at the
--| end is weakened by `gives`, and what is asked where a failure ends the
--| program by `givesFailed`, which is given that the piece gone well is
--| weakened too.
theorem Sql.Attempts.Keeps.weaken ∀ [attempts: Sql.Attempts db a] [rule: db → Prop] [strong weak: db → a → Prop]
    [strongFailed weakFailed: Prop → a → Prop] (kept: attempts.Keeps rule strong strongFailed)
    (gives: ∀ (left: db) (answer: a) => strong left answer → weak left answer)
    (givesFailed: ∀ (well weaker: Prop) (answer: a) => (well → weaker)
      → strongFailed well answer
      → weakFailed weaker answer):
    attempts.Keeps rule weak weakFailed :=
  match attempts with
    | Last left answer => gives left answer kept
    | Then left rest =>
      let (now, later) := kept
      (now, (now why holds => (later now why holds).weaken gives givesFailed))
    | OrEnds well answer => givesFailed _ _ answer (.weaken gives givesFailed) kept
    | OrGoesOn well rest =>
      let (first, later) := kept
      (first.weaken gives givesFailed, (now why holds => (later now why holds).weaken gives givesFailed))

--| [`Sql.Pieces.Keeps.keeps`] for a database that may fail: a program that
--| keeps the rule and a promise about its answer keeps the rule. So a proof
--| of [`Sql.keepsAnsweringThroughFailures`] with `.keeps` after it is one of
--| [`Sql.keepsThroughFailures`], which [`Sql.everyMixtureKeepsThroughFailures`]
--| asks for.
theorem Sql.Attempts.Keeps.keeps ∀ [rule: db → Prop] [holds: db → a → Prop] [start: db] [way: Sql.Way] [why: Text]
    [prog: () → {Sql db} a] (kept: Sql.keepsAnsweringThroughFailures rule holds start way why prog):
    Sql.keepsThroughFailures rule start way why prog :=
  kept.weaken (left answer both => both.left) (well weaker answer weakens both => weakens both.left)

--| [`Sql.Checked.fetchKeepsNothing`] for [`Sql.keepsThroughFailures`].
theorem Sql.Checked.fetchKeepsNothingThroughFailures ∀ [schema: Sql.Schema]
    (checked: Sql.Checked schema input row)
    (values: input) (rule: db → Prop) (start: db) (way: Sql.Way) (why: Text):
    ¬(Sql.keepsThroughFailures rule start way why (() => Fail.toResult (() => checked.fetch values))) :=
  (left: Sql.NeedsMeaning checked.written.text) => match left with | ()

--| For this library's tests: adds the pair 1; if that fails, counts the
--| pairs and adds the pair 2.
def Sql.Example.addOrCount (): {Sql (List Sql.Example.Pair), Fail} Nat :=
  match Fail.toResult (() => Sql.Example.add 1) with
    | Ok _ => 100
    | Err _ =>
      let found := (Sql.Example.table.all.total Sql.count).fetch
      Sql.Example.add 2
      found

test "Sql.mixedWithFailures: a failed write that never lands, lands at once, or lands after the look" :=
  let serve: Nat → () → {Sql (List Sql.Example.Pair)} Result Nat Text := _ => () => Fail.toResult Sql.Example.addOrCount
  let after := (turns: List (Sql.Attempts.Turn Nat)) =>
    let mixture := Sql.mixedWithFailures serve [] turns
    (mixture.now.map .a, mixture.answered.map .answer)
  after [Arrives 0 Kept, GoesOn 0] == ([1], [Ok 100])
    ∧ after [Arrives 0 Kept, Fails 0 "lost", GoesOn 0, GoesOn 0] == ([2], [Ok 0])
    ∧ after [Arrives 0 Kept, Fails 0 "lost", Lands 0, GoesOn 0, GoesOn 0, Lands 0] == ([2, 1], [Ok 1])
    ∧ after [Arrives 0 Kept, Fails 0 "lost", GoesOn 0, Lands 0, GoesOn 0] == ([2, 1], [Ok 0])
    ∧ after [Arrives 0 Kept, Fails 0 "lost", Fails 0 "down"] == ([], [Err "down"])

--| For this library's tests: adds a pair the database numbers; if that
--| fails, adds another. The number of the one it was told of.
def Sql.Example.addAgain (): {Sql (List Sql.Example.Pair), Fail} Result Nat Sql.Clash :=
  let add := Sql.Example.numbered.add (a => { a, b = None })
  match Fail.toResult (() => add.save) with
    | Ok saved => saved
    | Err _ => add.save

test "Sql.mixedWithFailures: an add that failed and lands late has a number of its own, whichever comes first" :=
  let after := (landing: List (Sql.Attempts.Turn ())) =>
    let mixture :=
      Sql.mixedWithFailures
        (_ => () => Fail.toResult Sql.Example.addAgain)
        []
        ([Arrives () { reversed = False, numbers = [7], afterFailures = [[9]] }, Fails 0 "lost"] ++ landing)
    (mixture.now.map .a, mixture.answered.map .answer)
  after [GoesOn 0, Lands 0] == ([7, 9], [Ok (Ok 9)]) ∧ after [Lands 0, GoesOn 0] == ([9, 7], [Ok (Ok 9)])

test "Sql.mixedWithFailures: a transaction fails as a whole, even if its body catches a failure" :=
  let serve: Nat → () → {Sql (List Sql.Example.Pair)} Result (Result Nat Text) Text := _ =>
    () => Fail.toResult (() => Throw.toResult (() => Sql.transaction Sql.Example.addOrCount))
  let after := (turns: List (Sql.Attempts.Turn Nat)) =>
    let mixture := Sql.mixedWithFailures serve [] turns
    (mixture.now.map .a, mixture.answered.map .answer)
  after [Arrives 0 Kept, GoesOn 0, GoesOn 0] == ([1], [Ok (Ok 100)])
    ∧ after [Arrives 0 Kept, Fails 0 "lost", GoesOn 0] == ([], [Err "lost"])
    ∧ after [Arrives 0 Kept, Fails 0 "lost", Lands 0] == ([1], [Err "lost"])

--| For this library's tests: `prog` on a database that does what the first
--| `good` operations and marks ask, and is lost from then on.
def Sql.Example.lostAfter (good: Nat) (start: db) (prog: () → {Sql db} a): a :=
  let go: (Nat, Sql.World db) → a :=
    handle prog() with
      | return answer => _ => answer
      | Sql.ask _, resume => (left, world) =>
        if left == 0 then resume (Broken "lost") (0, world) else resume (Known world.now world.way) (left - 1, world)
      | Sql.write write, resume => (left, world) =>
        if left == 0 then resume (Err "lost") (0, world)
        else
          match write.apply world.now with
            | Ok now => resume (Ok (Ok ())) (left - 1, { world | now })
            | Err clash => resume (Ok (Err clash)) (left - 1, world)
      | Sql.add add, resume => (left, world) =>
        if left == 0 then resume (Err "lost") (0, world)
        else
          match add.onModel world.way world.now with
            | Ok (id, now) => resume (Ok (Ok id)) (left - 1, { world | now })
            | Err clash => resume (Ok (Err clash)) (left - 1, world)
      | Sql.mark mark, resume => (left, world) =>
        if left == 0 then resume (Err { why = "lost" }) (0, world) else resume (Ok ()) (left - 1, world.marked mark)
  go (good, { now = start, kept = [], way = Kept })

--| For this library's tests: whether a transaction round `body` ends in a
--| failure when the database is lost after `good` operations and marks.
def Sql.Example.fails (good: Nat) (body: () → {Sql (List Sql.Example.Pair), Fail, Throw Text} a): Bool :=
  (Sql.Example.lostAfter good [] (() => Fail.toResult (() => Throw.toResult (() => Sql.transaction body)))).isErr

test "Sql.attempts: wherever a transaction is lost, all that is seen outside is a failure, as at its beginning" :=
  -- `addOrCount` catches a failure and goes on; the others have a transaction inside, and refuse.
  let count: () → {Sql (List Sql.Example.Pair), Fail, Throw Text} Nat := Sql.Example.addOrCount
  [0, 1, 2, 3].map (good => Sql.Example.fails good count) == [True, True, True, False]
    ∧ [0, 1, 2, 3, 4, 5, 6, 7, 8, 9].map (good => Sql.Example.fails good (() => Fail.toResult Sql.Example.nested))
      == [True, True, True, True, True, True, True, True, True, False]
    ∧ [0, 1, 2, 3, 4, 5].map (good =>
      Sql.Example.fails good (() => Sql.Example.saveThenRefuse (Sql.Example.table.insert { a = 1, b = None })))
      == [True, True, True, True, True, False]
