-- A rule about every request, proved about the whole service.
namespace Race.Proofs
import Race (..)
import Std (Bool, DecEq, Fail, Http, List, Nat, Option, Result, Sql, Text, Throw, Void, byDecision)
import Std.Http (ApiError, Request, Response)
import Std.Sql.Clash (CantHold, IsMade, Missing, NotMade, StillUsed, Taken)

--| Everyone in the results is entered and has not withdrawn. It is about
--| two tables, so no constraint of the database says it.
def Event.Fair (event: Event): Prop :=
  ∀ (f ∈ event.finishes) => ∃ (r ∈ event.runners) => r.id = f.runner ∧ r.withdrawn = False

theorem foundFair ∀ (event after: Event) (name: Text) (id: Nat)
    (before: event.Fair) (done: (found name).Allows event (Ok (id, after))):
    after.Fair :=
  rewrite (found name).savedIs event id after done then before

theorem enterFair ∀ (event after: Event) (bib: Nat) (name: Text) (club: Option Nat) (category: Text) (id: Nat)
    (before: event.Fair) (done: (enter bib name club category).Allows event (Ok (id, after))):
    after.Fair :=
  rewrite (enter bib name club category).savedIs event id after done then
    (f member => match before f member with | (r, entered, fits) => (r, Inr entered, fits))

--| The runner recorded is the one that was read, who hadn't withdrawn.
theorem recordFair ∀ (event after: Event) (id seconds: Nat) (runner: Runner) (before: event.Fair)
    (read: runner ∈ (runnerById id).rows event)
    (running: runner.withdrawn = False)
    (done: (record id seconds).apply event = Ok after):
    after.Fair :=
  let (entered, isIt) := Race.Runners.table.all.whereSound ((Sql.is id).on (.id)) event runner read
  rewrite (record id seconds).savedIs event after done then
    (f member =>
      match member with
        | Inl new => (runner, entered, rewrite <- new then Sql.isSound (.id) id runner isIt, running)
        | Inr old => before f old)

--| Nobody with a finish is withdrawn.
theorem withdrawFair ∀ (event after: Event) (id: Nat) (before: event.Fair)
    (none: (finishOf id).rows event = [])
    (done: (withdraw id).apply event = Ok after):
    after.Fair :=
  rewrite (withdraw id).savedIs event after done then
    (f member =>
      let (r, entered, isIt, running) := before f member
      match held: ((Sql.is id).on (.id)).holds r with
        | False =>
          let kept := List.memMap _ r entered (r =>
            if ((Sql.is id).on (.id)).holds r then Sql.Change.all [Sql.to (.withdrawn) True] r else r)
          (r, rewrite held at kept then kept, isIt, running)
        | True =>
          let theirs: f.runner = id := isIt.flipped.trans (Sql.isSound (.id) id r held)
          let listed: f ∈ (finishOf id).rows event :=
            List.memFilterIntro event.finishes
              (((Sql.is id).on (.runner)).holds)
              member
              (rewrite Sql.isHoldsNat (.runner) id f, theirs then byDecision)
          Void.impossible (rewrite none at listed then listed))

--| After a runner is removed, every finish still has its runner: what the
--| database's foreign key says.
theorem removeLeaves ∀ (event after: Event) (id: Nat)
    (done: (remove id).apply event = Ok after):
    after.finishes.all (Event.finishOf.present after) = True :=
  let left := event.runners.filter (r => !(((Sql.is id).on (.id)).holds r))
  match taken: Race.Runners.table.uniques.find (unique => !(unique.kept left)) with
    | None =>
      match missing: Race.Runners.table.references.find (reference =>
        !(left.all (reference.present (Race.Runners.table.put event left)))) with
        | None =>
          match used: Race.Runners.table.referredBy.find (referrer =>
            !(referrer.intact (Race.Runners.table.put event left))) with
            | None =>
              let holds :=
                List.findNoneFails
                  [Event.finishOf.back]
                  (referrer => !(referrer.intact (Race.Runners.table.put event left)))
                  used
                  Event.finishOf.back
                  (Inl byComputing)
              rewrite <- Result.okInjective done then cases

--| A runner with a finish isn't removed.
theorem removeFair ∀ (event after: Event) (id: Nat) (before: event.Fair)
    (done: (remove id).apply event = Ok after):
    after.Fair :=
  let intact := removeLeaves event after id done
  rewrite (remove id).savedIs event after done at intact then
    rewrite (remove id).savedIs event after done then
      (f member =>
        let (r, entered, isIt, running) := before f member
        match held: ((Sql.is id).on (.id)).holds r with
          | False => (r, List.memFilterIntro event.runners _ entered (rewrite held), isIt, running)
          | True =>
            let there := List.allMember _ event.finishes intact f member
            let (other, listed, same) := List.anyMember _ _ (List.anyToAny _ _ there)
            let (_, notIt) := List.memFilter event.runners _ listed
            let written: Sql.Value.Whole other.id.toInt = Sql.Value.Whole f.runner.toInt := DecEq.sound same
            let itsId: other.id = id :=
              (cases: other.id = f.runner).trans (isIt.flipped.trans (Sql.isSound (.id) id r held))
            let passes: ((Sql.is id).on (.id)).holds other = True :=
              rewrite Sql.isHoldsNat (.id) id other, itsId then byDecision
            Void.impossible (Bool.falseNotTrue (rewrite passes at notIt then notIt)))

--| Whatever is asked of the service, everyone in the results is still
--| entered and has not withdrawn. Proof idea: one proof for each route;
--| the routes that only read leave the race as it was, and each of the
--| four that write leans on its lemma above, with what the handler read
--| before it wrote.
theorem everyRequestKeepsFair ∀ (event: Event) (way: Sql.Way) (request: Request) (before: event.Fair):
    Sql.keeps Event.Fair event way (() => Fail.toResult (() => Throw.toResult (() => respond request))) :=
  Http.Routes.everyRespond _ request
    (answer =>
      let service: () → {Throw ApiError, Fail, Sql Event} Response := () => answer ()
      Sql.keeps Event.Fair event way (() => Fail.toResult (() => Throw.toResult service)))
    before
    (allowed => before)
    (
      Http.Route.onKeeps _ _ _ _ _
        (new =>
          match ran: (found new.name).onModel way event with
            | Ok (id, after) => foundFair event after new.name id before (Sql.Add.onModelSaved _ way event after id ran)
            | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (entry =>
          match ran: (enter entry.bib.toNat entry.name (entry.club.map .toNat) entry.chosen).onModel way event with
            | Ok (id, after) =>
              enterFair event after entry.bib.toNat entry.name
                (entry.club.map .toNat)
                entry.chosen
                id
                before
                (Sql.Add.onModelSaved _ way event after id ran)
            | Err clash =>
              match clash with
                | Taken _ => before
                | Missing _ _ _ => before
                | StillUsed _ _ _ => before
                | CantHold _ _ => before
                | IsMade _ _ => before
                | NotMade _ => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _ (club => before) (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (id =>
          match saved: (remove id).apply event with
            | Ok after => removeFair event after id before saved
            | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        ((id, arrival) =>
          match Sql.Closed.aroundIs with
            | Witness closed same =>
              rewrite same then
                match read: (runnerById id).first.means way event with
                  | None => before
                  | Some runner =>
                    match out: runner.withdrawn with
                      | True => before
                      | False =>
                        match saved: (record id arrival.seconds.toNat).apply event with
                          | Ok after =>
                            recordFair event after id arrival.seconds.toNat runner before
                              (Sql.Query.firstFrom (runnerById id) way event runner read)
                              out
                              saved
                          | Err clash => before)
        (error refused => before),
      Http.Route.onKeeps _ _ _ _ _
        (id =>
          match Sql.Closed.aroundIs with
            | Witness closed same =>
              rewrite same then
                match finish: (finishOf id).first.means way event with
                  | Some _ => before
                  | None =>
                    match read: (runnerById id).first.means way event with
                      | None => before
                      | Some runner =>
                        match saved: (withdraw id).apply event with
                          | Ok after =>
                            withdrawFair event after id before
                              (Sql.Query.firstNone (finishOf id) way event finish)
                              saved
                          | Err clash => before)
        (error refused => before),
      Http.Route.fixedKeeps _ _ _ _ _ before,
      Http.Route.fixedKeeps _ _ _ _ _ before,
      ()
    )

--| However many requests come, and however the things they do to the
--| database fall between one another, everyone in the results is entered
--| and has not withdrawn.
theorem everyMixtureKeepsFair ∀ (event: Event) (turns: List (Sql.Turn Request)) (before: event.Fair):
    (Sql.mixed (request => () => Fail.toResult (() => Throw.toResult (() => respond request))) event turns).now.Fair :=
  Sql.everyMixtureKeeps Event.Fair _ event turns (request way now => everyRequestKeepsFair now way request) before
