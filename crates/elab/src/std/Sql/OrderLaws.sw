import Sql.Pieces (Last, Then, Stuck)
import Sql.Turn (Arrives, GoesOn)
import Sql.Way (Kept, Reversed)

-- That `Sql.everyOrder` leaves out no mixture, though it doesn't play every
-- order. A file of its own, so that programs using `Sql` don't check this
-- proof.

--| For the proof of [`Sql.Mixture.memApart`]: what a request's next piece
--| does, wherever the request stands: the state it leaves, the request if
--| it goes on, and its answer if it ended.
type Sql.Mixture.Step (request: Type) (db: Type) (a: Type) = {
  left: db,
  still: List (Sql.Mixture.Open request db a),
  said: List (Sql.Mixture.Answered request db a)
}

--| The next piece of `one` from the state `now`. A request that can't go on
--| ([`Sql.Mixture.turn`]) stays as it is.
def Sql.Mixture.Open.step (one: Sql.Mixture.Open request db a) (now: db): Sql.Mixture.Step request db a :=
  match one.next now with
    | Last left answer => { left, still = [], said = [{ asked = one.asked, left, answer }] }
    | Then left rest => { left, still = [{ asked = one.asked, next = rest }], said = [] }
    | Stuck _ => { left = now, still = [one], said = [] }

--| The mixture after `one`, which stands between `earlier` and `later`, does
--| its next piece.
def Sql.Mixture.wentOn (now: db) (answered: List (Sql.Mixture.Answered request db a))
    (earlier later: List (Sql.Mixture.Open request db a)) (one: Sql.Mixture.Open request db a):
    Sql.Mixture request db a :=
  {
    now = (one.step now).left,
    open = earlier ++ (one.step now).still ++ later,
    answered = (one.step now).said ++ answered
  }

--| For the proof of [`Sql.Mixture.memApart`]: a turn of the request after
--| `earlier`, in words of [`Sql.Mixture.Open.step`].
theorem Sql.Mixture.turnAt ∀ (serve: request → () → {Sql db} a) (now: db)
    (answered: List (Sql.Mixture.Answered request db a)) (earlier later: List (Sql.Mixture.Open request db a))
    (one: Sql.Mixture.Open request db a) (place: Nat)
    (at: earlier.length = place):
    ({ now, open = earlier ++ [one, ..later], answered }: Sql.Mixture request db a).turn serve (GoesOn place)
      = Sql.Mixture.wentOn now answered earlier later one :=
  rewrite <- at then
    match found: one.next now with
      | Last left answer =>
        rewrite List.dropAppend earlier [one, ..later], found, List.takeAppend earlier [one, ..later]
      | Then left rest => rewrite List.dropAppend earlier [one, ..later], found, List.takeAppend earlier [one, ..later]
      | Stuck text => rewrite List.dropAppend earlier [one, ..later], found, List.takeAppend earlier [one, ..later]

--| A request that did a piece goes on or has answered, and not both.
theorem Sql.Mixture.stepOne ∀ (one: Sql.Mixture.Open request db a) (now: db):
    (one.step now).said.length + (one.step now).still.length = 1 :=
  match one.next now with | Last _ _ | Then _ _ | Stuck _ => byComputing

--| Two requests' pieces that both leave the database as it is, at most one
--| of them ending its request, come to one mixture in either order.
--|
--| Proof idea: written out with [`Sql.Mixture.wentOn`], both have the
--| database `now` and the same requests open, and their answers are the
--| older one's and the newer one's in some order, of which one is none.
theorem Sql.Mixture.swap ∀ (serve: request → () → {Sql db} a) (now: db)
    (answered: List (Sql.Mixture.Answered request db a))
    (early between late: List (Sql.Mixture.Open request db a)) (older newer: Sql.Mixture.Open request db a)
    (olderQuiet: (older.step now).left = now)
    (newerQuiet: (newer.step now).left = now)
    (one: (older.step now).said = [] ∨ (newer.step now).said = []):
    ∃ (next: Nat) => next < (Sql.Mixture.wentOn now answered early (between ++ [newer, ..late]) older).open.length
      ∧ (Sql.Mixture.wentOn now answered (early ++ [older, ..between]) late newer).turn serve (GoesOn early.length)
        = (Sql.Mixture.wentOn now answered early (between ++ [newer, ..late]) older).turn serve (GoesOn next) :=
  let front := early ++ (older.step now).still ++ between
  let first: Sql.Mixture.wentOn now answered early (between ++ [newer, ..late]) older
    = { now, open = front ++ [newer, ..late], answered = (older.step now).said ++ answered } :=
    rewrite olderQuiet, List.appendAssoc, List.appendAssoc
  let second: Sql.Mixture.wentOn now answered (early ++ [older, ..between]) late newer
    = {
      now,
      open = early ++ [older, ..(between ++ (newer.step now).still ++ late)],
      answered = (newer.step now).said ++ answered
    } :=
    rewrite newerQuiet, List.appendAssoc
  let said: (older.step now).said ++ ((newer.step now).said ++ answered)
    = (newer.step now).said ++ ((older.step now).said ++ answered) :=
    match one with | Inl none | Inr none => rewrite none
  Witness front.length
    (Both
      (rewrite first, List.lengthAppend front [newer, ..late] then arithmetic)
      (rewrite first,
          second,
          Sql.Mixture.turnAt serve now _ early _ older early.length byComputing,
          Sql.Mixture.turnAt serve now _ front late newer front.length byComputing,
          olderQuiet,
          newerQuiet,
          said,
          List.appendAssoc,
          List.appendAssoc))

--| What [`Sql.Mixture.quiet`] says: the database is as it was, and where the
--| request didn't end there are as many open as before.
theorem Sql.Mixture.quietSays ∀ [same: DecEq db] (mixture after: Sql.Mixture request db a) (ends: Bool)
    (quiet: mixture.quiet after = Some ends):
    after.now = mixture.now ∧ (ends = False → ¬(after.open.length < mixture.open.length)) :=
  match at: (after.now == mixture.now: Bool), quiet with
    | True, quiet => (
      DecEq.sound at,
      (notEnded less => Bool.falseNotTrue (rewrite <- notEnded, <- Option.someInjective quiet then less))
    )
    | False, quiet =>
      match quiet with
        | ()

--| What [`Sql.Mixture.quiet`] says of a piece, in words of [`Sql.Mixture.Open.step`].
theorem Sql.Mixture.quietStep ∀ [same: DecEq db] (now: db) (answered: List (Sql.Mixture.Answered request db a))
    (earlier later: List (Sql.Mixture.Open request db a)) (one: Sql.Mixture.Open request db a) (ends: Bool)
    (quiet: ({ now, open = earlier ++ [one, ..later], answered }: Sql.Mixture request db a).quiet
      (Sql.Mixture.wentOn now answered earlier later one)
      = Some ends):
    (one.step now).left = now ∧ (ends = False → (one.step now).said = []) :=
  let (left, goesOn) :=
    Sql.Mixture.quietSays
      { now, open = earlier ++ [one, ..later], answered }
      (Sql.Mixture.wentOn now answered earlier later one)
      ends
      quiet
  (
    left,
    (notEnded =>
      let more := goesOn notEnded
      let onlyOne := Sql.Mixture.stepOne one now
      match said: (one.step now).said with
        | [] => byComputing
        | [_, ..others] =>
          let none: (one.step now).still = [] := List.lengthZero _ (arithmetic)
          (more (rewrite none, List.lengthAppend, List.lengthAppend then arithmetic)).impossible)
  )

--| [`Sql.Mixture.quietStep`] of a turn.
theorem Sql.Mixture.quietAt ∀ [same: DecEq db] (serve: request → () → {Sql db} a) (now: db)
    (answered: List (Sql.Mixture.Answered request db a)) (earlier later: List (Sql.Mixture.Open request db a))
    (one: Sql.Mixture.Open request db a) (ends: Bool) (mixture: Sql.Mixture request db a)
    (whole: mixture = { now, open = earlier ++ [one, ..later], answered })
    (quiet: mixture.quiet (mixture.turn serve (GoesOn earlier.length)) = Some ends):
    (one.step now).left = now ∧ (ends = False → (one.step now).said = []) :=
  Sql.Mixture.quietStep now answered earlier later one ends
    (rewrite <- Sql.Mixture.turnAt serve now answered earlier later one earlier.length byComputing, <- whole then quiet)

--| [`Sql.Mixture.repeated`] with the two requests' places written out.
--| Proof idea: [`Sql.Mixture.quietStep`] says of each request that it left
--| the database as it was, and that the one that went on has no answer,
--| which is what [`Sql.Mixture.swap`] asks.
theorem Sql.Mixture.repeatedAt ∀ [same: DecEq db] (serve: request → () → {Sql db} a) (now: db)
    (answered: List (Sql.Mixture.Answered request db a)) (early between late: List (Sql.Mixture.Open request db a))
    (older newer: Sql.Mixture.Open request db a) (mixture: Sql.Mixture request db a)
    (whole: mixture = { now, open = (early ++ [older, ..between]) ++ [newer, ..late], answered }) (ended ends: Bool)
    (first: mixture.quiet (mixture.turn serve (GoesOn (early ++ [older, ..between]).length)) = Some ended)
    (second: (mixture.turn serve (GoesOn (early ++ [older, ..between]).length)).quiet
      ((mixture.turn serve (GoesOn (early ++ [older, ..between]).length)).turn serve (GoesOn early.length))
      = Some ends)
    (one: (ended && ends) = False):
    ∃ (next: Nat) => next < (mixture.turn serve (GoesOn early.length)).open.length
      ∧ (mixture.turn serve (GoesOn (early ++ [older, ..between]).length)).turn serve (GoesOn early.length)
        = (mixture.turn serve (GoesOn early.length)).turn serve (GoesOn next) :=
  let front := early ++ [older, ..between]
  let toNewer: mixture.turn serve (GoesOn front.length) = Sql.Mixture.wentOn now answered front late newer :=
    rewrite whole then Sql.Mixture.turnAt serve now answered front late newer front.length byComputing
  let toOlder: mixture.turn serve (GoesOn early.length)
    = Sql.Mixture.wentOn now answered early (between ++ [newer, ..late]) older :=
    rewrite whole, List.appendAssoc then
      Sql.Mixture.turnAt serve now answered early (between ++ [newer, ..late]) older early.length byComputing
  let (newerQuiet, newerGoesOn) :=
    Sql.Mixture.quietStep now answered front late newer ended (rewrite <- toNewer, <- whole then first)
  let apart: Sql.Mixture.wentOn now answered front late newer
    = {
      now,
      open = early ++ [older, ..(between ++ (newer.step now).still ++ late)],
      answered = (newer.step now).said ++ answered
    } :=
    rewrite newerQuiet, List.appendAssoc
  let onNewer: Sql.Mixture request db a := {
    now,
    open = early ++ [older, ..(between ++ (newer.step now).still ++ late)],
    answered = (newer.step now).said ++ answered
  }
  let made: mixture.turn serve (GoesOn front.length) = onNewer := Eq.trans toNewer apart
  let (olderQuiet, olderGoesOn) := Sql.Mixture.quietAt serve now _ early _ older ends _ made second
  let oneGoesOn: (older.step now).said = [] ∨ (newer.step now).said = [] := match ended, ends with
    | False, _ => Inr (newerGoesOn byComputing)
    | True, False => Inl (olderGoesOn byComputing)
  rewrite toNewer, toOlder then
    Sql.Mixture.swap serve now answered early between late older newer olderQuiet newerQuiet oneGoesOn

--| A piece that leaves the database as it is, then one of an older request
--| that does too, at most one of them ending its request: the older one's
--| first, and then the other's, comes to the same mixture.
theorem Sql.Mixture.repeated ∀ [same: DecEq db] (mixture: Sql.Mixture request db a) (serve: request → () → {Sql db} a)
    (earlier place: Nat) (ended ends: Bool)
    (less: place < earlier)
    (within: earlier < mixture.open.length)
    (first: mixture.quiet (mixture.turn serve (GoesOn earlier)) = Some ended)
    (second: (mixture.turn serve (GoesOn earlier)).quiet
      ((mixture.turn serve (GoesOn earlier)).turn serve (GoesOn place))
      = Some ends)
    (one: (ended && ends) = False):
    ∃ (next: Nat) => next < (mixture.turn serve (GoesOn place)).open.length
      ∧ (mixture.turn serve (GoesOn earlier)).turn serve (GoesOn place)
        = (mixture.turn serve (GoesOn place)).turn serve (GoesOn next) :=
  match List.splitAtPlace mixture.open earlier within with
    | Witness front (Witness newer (Witness late (Both parts at))) =>
      match List.splitAtPlace front place (rewrite at then less) with
        | Witness early (Witness older (Witness between (Both split atPlace))) =>
          let whole: mixture
            = {
              now = mixture.now,
              open = (early ++ [older, ..between]) ++ [newer, ..late],
              answered = mixture.answered
            } :=
            rewrite <- split, <- parts
          rewrite <- atPlace, <- at, split then
            Sql.Mixture.repeatedAt serve mixture.now mixture.answered early between late older newer mixture whole ended
                ends
                (rewrite <- split, at then first)
                (rewrite <- split, at, atPlace then second)
                one

--| There is a request where there is a place for one.
theorem Sql.Mixture.someOpen ∀ (xs: List a) (place: Nat) (within: place < xs.length): xs.isEmpty = False :=
  match xs with | [_, .._] => byComputing

--| [`Sql.Mixture.apart`] of a mixture with requests open, one piece on.
theorem Sql.Mixture.memApartSucc ∀ [same: DecEq db] [before: Option (Nat, Bool)] [rest: Nat]
    [last: Sql.Mixture request db a] (mixture: Sql.Mixture request db a) (serve: request → () → {Sql db} a)
    (some: mixture.open.isEmpty = False):
    last ∈ mixture.apart serve before (Succ rest)
      ↔ ∃ (place: Nat) => place < mixture.open.length
        ∧ Sql.Mixture.repeats before place (mixture.quiet (mixture.turn serve (GoesOn place))) = False
        ∧ last ∈ (mixture.turn serve (GoesOn place)).apart serve
          ((mixture.quiet (mixture.turn serve (GoesOn place))).map (ends => (place, ends)))
          rest :=
  {
    forward = member =>
      match List.memFlatMap.forward (rewrite some at member then member) with
        | Witness place (Both inRange found) =>
          match skipped: Sql.Mixture.repeats before place
            (mixture.quiet (mixture.turn serve (GoesOn place))), found with
            | True, found => found.impossible
            | False, found => Witness place ((List.memRangeBounds _ _ _ inRange).right, byComputing, found),
    backward = match
      | Witness place (Both less (Both kept later)) =>
        rewrite some then
          List.memFlatMap.backward
            (Witness place (Both (List.memRangeOf _ _ _ (Both byComputing less)) (rewrite kept then later)))
  }

--| [`Sql.Mixture.ends`] of a mixture with requests open, one piece on.
theorem Sql.Mixture.memEndsSucc ∀ [rest: Nat] [last: Sql.Mixture request db a]
    (mixture: Sql.Mixture request db a) (serve: request → () → {Sql db} a)
    (some: mixture.open.isEmpty = False):
    last ∈ mixture.ends serve (Succ rest)
      ↔ ∃ (place: Nat) => place < mixture.open.length ∧ last ∈ (mixture.turn serve (GoesOn place)).ends serve rest :=
  {
    forward = member =>
      match List.memFlatMap.forward (rewrite some at member then member) with
        | Witness place (Both inRange found) => Witness place ((List.memRangeBounds _ _ _ inRange).right, found),
    backward = match
      | Witness place (Both less later) =>
        rewrite some then
          List.memFlatMap.backward (Witness place (Both (List.memRangeOf _ _ _ (Both byComputing less)) later))
  }

--| Nothing is made up: what is left is among all the orders.
theorem Sql.Mixture.apartInEnds ∀ [same: DecEq db] (pieces: Nat) (mixture: Sql.Mixture request db a)
    (serve: request → () → {Sql db} a) (before: Option (Nat, Bool)) (last: Sql.Mixture request db a)
    (member: last ∈ mixture.apart serve before pieces):
    last ∈ mixture.ends serve pieces :=
  match pieces with
    | Zero => member
    | Succ rest =>
      match Bool.trueOrFalse mixture.open.isEmpty with
        | Inl empty => rewrite empty at member then rewrite empty then member
        | Inr empty =>
          match (Sql.Mixture.memApartSucc mixture serve empty).forward member with
            | Witness place (Both less (Both _ later)) =>
              (Sql.Mixture.memEndsSucc mixture serve empty).backward
                (Witness place (Both less (Sql.Mixture.apartInEnds rest _ serve _ last later)))

--| What follows a quiet piece is played after it, or after an older piece
--| that could have come before it. Proof idea: the piece after it is left
--| out only where [`Sql.Mixture.repeats`] holds, and that is what
--| [`Sql.Mixture.repeated`] asks to have the two the other way round.
theorem Sql.Mixture.apartOr ∀ [same: DecEq db] (pieces: Nat) (mixture: Sql.Mixture request db a)
    (serve: request → () → {Sql db} a) (earlier: Nat)
    (within: earlier < mixture.open.length) (last: Sql.Mixture request db a)
    (member: last ∈ (mixture.turn serve (GoesOn earlier)).apart serve None pieces):
    last ∈ (mixture.turn serve (GoesOn earlier)).apart serve
      ((mixture.quiet (mixture.turn serve (GoesOn earlier))).map (ends => (earlier, ends)))
      pieces
      ∨ (∃ (place: Nat) => place < earlier ∧ last ∈ (mixture.turn serve (GoesOn place)).ends serve pieces) :=
  match pieces with
    | Zero => Inl member
    | Succ rest =>
      let next := mixture.turn serve (GoesOn earlier)
      match Bool.trueOrFalse next.open.isEmpty with
        | Inl empty => Inl (rewrite empty at member then rewrite empty then member)
        | Inr empty =>
          match (Sql.Mixture.memApartSucc [before := None] [rest := rest] next serve empty).forward member with
            | Witness place (Both less (Both _ later)) =>
              let keptHere: Sql.Mixture.repeats
                ((mixture.quiet next).map (ends => (earlier, ends)))
                place
                (next.quiet (next.turn serve (GoesOn place)))
                = False
                → last ∈ next.apart serve ((mixture.quiet next).map (ends => (earlier, ends))) (Succ rest) :=
                kept =>
                  (Sql.Mixture.memApartSucc next serve empty).backward (Witness place (Both less (Both kept later)))
              match first: mixture.quiet next, second: next.quiet (next.turn serve (GoesOn place)) with
                | Some ended, Some ends =>
                  match repeats: (place < earlier && !(ended && ends): Bool) with
                    | False => Inl (keptHere repeats)
                    | True =>
                      let (older, notBoth) := (Bool.andReads _ _).forward repeats
                      match Sql.Mixture.repeated mixture serve earlier place ended ends older within first second
                        (Bool.notTrue _ notBoth) with
                        | Witness after (Both stillOpen same) =>
                          let there := Sql.Mixture.apartInEnds rest _ serve _ last later
                          Inr
                            (Witness place
                              (Both older
                                ((Sql.Mixture.memEndsSucc _ serve (Sql.Mixture.someOpen _ after stillOpen)).backward
                                  (Witness after (Both stillOpen (rewrite <- same then there))))))
                | None, _ => Inl (keptHere byComputing)
                | Some _, None => Inl (keptHere byComputing)

--| An order that goes on at `place` is played, there or at an older piece's place.
theorem Sql.Mixture.endsAtInApart ∀ [same: DecEq db] (rest: Nat) (mixture: Sql.Mixture request db a)
    (serve: request → () → {Sql db} a) (last: Sql.Mixture request db a)
    (some: mixture.open.isEmpty = False)
    (fewer: ∀ (mixture: Sql.Mixture request db a) => last ∈ mixture.ends serve rest
      → last ∈ mixture.apart serve None rest) (bound place: Nat)
    (below: place < bound)
    (within: place < mixture.open.length)
    (member: last ∈ (mixture.turn serve (GoesOn place)).ends serve rest):
    last ∈ mixture.apart serve None (Succ rest) :=
  match bound with
    | Succ bound =>
      match Sql.Mixture.apartOr rest mixture serve place within last (fewer _ member) with
        | Inl here =>
          (Sql.Mixture.memApartSucc [before := None] [rest := rest] mixture serve some).backward
            (Witness place (Both within (Both byComputing here)))
        | Inr (Witness older (Both before there)) =>
          Sql.Mixture.endsAtInApart rest mixture serve last some fewer bound older (arithmetic) (arithmetic) there

--| Nothing is lost: each of all the orders is played, or one that comes to
--| the same.
theorem Sql.Mixture.endsInApart ∀ [same: DecEq db] (pieces: Nat) (mixture: Sql.Mixture request db a)
    (serve: request → () → {Sql db} a) (last: Sql.Mixture request db a)
    (member: last ∈ mixture.ends serve pieces):
    last ∈ mixture.apart serve None pieces :=
  match pieces with
    | Zero => member
    | Succ rest =>
      match Bool.trueOrFalse mixture.open.isEmpty with
        | Inl empty => rewrite empty at member then rewrite empty then member
        | Inr some =>
          match (Sql.Mixture.memEndsSucc mixture serve some).forward member with
            | Witness place (Both within there) =>
              Sql.Mixture.endsAtInApart rest mixture serve last some
                (mixture => Sql.Mixture.endsInApart rest mixture serve last)
                (Succ place)
                place
                (arithmetic)
                within
                there

--| **[`Sql.Mixture.apart`] leaves out nothing that can happen**: the
--| mixtures it gives are exactly those of [`Sql.Mixture.ends`], each with
--| the same database, the same requests open and the same answers in the
--| same order. It only gives them fewer times.
--|
--| Proof idea: say an order goes on at some place and is not played
--| there, since what follows is a piece of an older request and both
--| leave the database as it is. Then the two pieces the other way round
--| come to the same mixture ([`Sql.Mixture.swap`]), and that order goes on
--| at a smaller place. This can't go on for ever, so one of them is played.
theorem Sql.Mixture.memApart ∀ [auto same: DecEq db] (mixture: Sql.Mixture request db a)
    (serve: request → () → {Sql db} a) (pieces: Nat) (last: Sql.Mixture request db a):
    last ∈ mixture.apart serve None pieces ↔ last ∈ mixture.ends serve pieces :=
  {
    forward = Sql.Mixture.apartInEnds pieces mixture serve None last,
    backward = Sql.Mixture.endsInApart pieces mixture serve last
  }

--| With one way there is one choice: every request is answered it.
theorem Sql.arrivalsOne ∀ (way: Sql.Way) (requests: List request):
    Sql.arrivals [way] requests = [requests.map (asked => Arrives asked way)] :=
  match requests with
    | [] => byComputing
    | [_, ..later] => rewrite Sql.arrivalsOne way later

--| What [`Sql.arrivals`] gives: the requests arriving with some list of
--| ways, one for each request, all from among `ways`.
theorem Sql.memArrivals ∀ (ways: List Sql.Way) (requests: List request) (turns: List (Sql.Turn request)):
    turns ∈ Sql.arrivals ways requests
      ↔ ∃ (given: List Sql.Way) => given.length = requests.length
        ∧ given ⊆ ways
        ∧ requests.zipWith given Arrives = turns :=
  match requests with
    | [] => {
      forward = match
        | Inl same => Witness [] (byComputing, (way none => none.impossible), same)
        | Inr none => none.impossible,
      backward = match
        | Witness _ (_, _, same) => Inl same
    }
    | [asked, ..later] => {
      forward = member =>
        match List.memFlatMap.forward member with
          | Witness way (Both among found) =>
            match List.memMapElim _ _ _ found with
              | Witness rest (Both there is) =>
                match (Sql.memArrivals ways later rest).forward there with
                  | Witness given (long, all, same) => Witness [way, ..given] (
                    (rewrite long),
                    (each =>
                      match
                        | Inl first => rewrite <- first then among
                        | Inr more => all each more),
                    (rewrite <- is, <- same)
                  ),
      backward = match
        | Witness [] (long, _, _) =>
          match long with
            | ()
        | Witness [way, ..given] (long, all, same) =>
          let there :=
            (Sql.memArrivals ways later (later.zipWith given Arrives)).backward
              (Witness given ((arithmetic), (each more => all each (Inr more)), byComputing))
          List.memFlatMap.backward
            (Witness way
              (Both
                (all way (Inl byComputing))
                (rewrite <- same then List.memMap _ _ there (turns => [Arrives asked way, ..turns]))))
    }

--| [`Sql.everyOrder`] gives what every order comes to: a mixture is among
--| what it gives exactly when some order of the requests' pieces, of all
--| there are, ends in it. This is with every request answered the one `way`;
--| [`Sql.memEveryOrderWays`] is for more.
theorem Sql.memEveryOrder ∀ [auto same: DecEq db] (serve: request → () → {Sql db} a) (start: db)
    (requests: List request) (way: Sql.Way) (pieces: Nat) (last: Sql.Mixture request db a):
    last ∈ Sql.everyOrder serve start requests (way := way) (pieces := pieces)
      ↔ last ∈ (Sql.mixed serve start (requests.map (asked => Sql.Turn.Arrives asked way))).ends serve pieces :=
  rewrite Sql.arrivalsOne, List.appendNil then Sql.Mixture.memApart _ serve pieces last

--| [`Sql.memEveryOrder`] where `ways` are given: a mixture is among what
--| [`Sql.everyOrder`] gives exactly when, for some ways `given` from among
--| `ways`, one for each request, alike or not, some order of the pieces
--| ends in it.
theorem Sql.memEveryOrderWays ∀ [auto same: DecEq db] (serve: request → () → {Sql db} a) (start: db)
    (requests: List request) (ways: List Sql.Way) (pieces: Nat) (last: Sql.Mixture request db a):
    last ∈ Sql.everyOrder serve start requests (ways := ways) (pieces := pieces)
      ↔ ∃ (given: List Sql.Way) => given.length = requests.length
        ∧ given ⊆ ways
        ∧ last ∈ (Sql.mixed serve start (requests.zipWith given Arrives)).ends serve pieces :=
  {
    forward = member =>
      match List.memFlatMap.forward member with
        | Witness arrived (Both among found) =>
          match (Sql.memArrivals ways requests arrived).forward among with
            | Witness given (long, all, same) =>
              Witness given (long, all, (rewrite same then (Sql.Mixture.memApart _ serve pieces last).forward found)),
    backward = match
      | Witness given (long, all, found) =>
        List.memFlatMap.backward
          (Witness _
            (Both
              ((Sql.memArrivals ways requests _).backward (Witness given (long, all, byComputing)))
              ((Sql.Mixture.memApart _ serve pieces last).backward found)))
  }

--| For this library's tests: begins the first row it is given, which is to
--| add a row 10 above it, unless some row is begun. The read and the write
--| are apart, which is the mistake.
@[allow "split-transaction"] -- the tests below are about what it gets wrong
def Sql.Example.begin (): {Sql (List Sql.Example.Pair), Fail} () :=
  let rows := Sql.Example.table.all.fetch
  if rows.any (row => row.a > 10) then ()
  else
    match rows with
      | [first, .._] => Sql.Example.add (first.a + 10)
      | [] => ()

test "Sql.everyOrder: that two requests begin two rows is found only where their reads come in two orders" :=
  let begun: List Sql.Way → List Nat := ways =>
    Sql.everyOrder
      (_ => () => (Fail.toResult Sql.Example.begin).isOk)
      [{ a = 1, b = None }, { a = 2, b = None }]
      ["Ada", "Bob"]
      (ways := ways)
      |> .map (after => (after.now.filter (row => row.a > 10)).length)
  begun [Kept] == [1, 1, 1, 1] ∧ begun [Reversed] == [1, 1, 1, 1] ∧ (begun [Kept, Reversed]).maximum == Some 2

test "Sql.everyOrder: with no ways given, each request is answered `way`" :=
  let begun: List (Sql.Mixture Nat (List Sql.Example.Pair) Bool) → List (List Nat) := .map (after => after.now.map .a)
  let serve: Nat → () → {Sql (List Sql.Example.Pair)} Bool := _ => () => (Fail.toResult Sql.Example.begin).isOk
  let start: List Sql.Example.Pair := [{ a = 1, b = None }, { a = 2, b = None }]
  begun (Sql.everyOrder serve start [1, 2]) == begun (Sql.everyOrder serve start [1, 2] (ways := [Kept]))
    ∧ begun (Sql.everyOrder serve start [1, 2] (way := Reversed))
      == begun (Sql.everyOrder serve start [1, 2] (ways := [Reversed]))
    ∧ begun (Sql.everyOrder serve start [1, 2]) ≠ begun (Sql.everyOrder serve start [1, 2] (way := Reversed))

test "Sql.everyOrder: two requests that read twice are played in 2 orders of 6, and two that add in all 6" :=
  let counts: (Nat → () → {Sql (List Sql.Example.Pair)} Nat) → (Nat, Nat) := serve =>
    let arrived := Sql.mixed serve [] [Sql.Turn.Arrives 1 Kept, Sql.Turn.Arrives 2 Kept]
    ((arrived.ends serve 12).length, (Sql.everyOrder serve [] [1, 2]).length)
  counts (_ => () => (Fail.toResult Sql.Example.countTwice).isOk.toNat) == (6, 2)
    ∧ counts (asked => () => (Fail.toResult (() => (Sql.Example.add asked, Sql.Example.add (asked + 2)))).isOk.toNat)
      == (6, 6)
