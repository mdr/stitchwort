namespace Tiny.Proofs
import Std (Bool, List, Map, Nat, Or, Result, Text)
import Tiny (..)
import Tiny.Spec (..)

def sureOf (kind: Kind): Slot := { kind, sure = True }

theorem partsSure ∀ (slot other: Slot) (kind: Kind)
    (kinds: (slot.kind == other.kind) = True)
    (same: sureOf kind = { slot | sure = slot.sure && other.sure }):
    slot = sureOf kind ∧ other = sureOf kind :=
  match slot, other with
    | { kind = Numbers, sure = True }, { kind = Numbers, sure = True } => cases
    | { kind = Truths, sure = True }, { kind = Truths, sure = True } => cases

theorem sameKind ∀ (kind: Kind): (kind == kind) = True := cases

theorem joinOntoSure ∀ (slots: List (Text, Slot)) (joined b after: Kinds) (name: Text) (kind: Kind)
    (done: Kinds.joinOnto joined b slots = Ok after)
    (is: after.get name = Some (sureOf kind)):
    joined.get name = Some (sureOf kind) ∨ (name, sureOf kind) ∈ slots ∧ b.get name = Some (sureOf kind) :=
  match slots with
    | [] => cases
    | [(own, slot), ..rest] =>
      match hb: b.get own with
        | None =>
          match joinOntoSure rest (joined.insert own { slot | sure = False }) b after name kind done is with
            | Inr (later, inB) => Inr (Both (Inr later) inB)
            | Inl now =>
              match Map.getInsertCases joined own { slot | sure = False } name (sureOf kind) now with
                | Inl (_, same) => cases
                | Inr before => Inl before
        | Some other =>
          match hk: slot.kind == other.kind with
            | True =>
              match joinOntoSure rest
                (joined.insert own { slot | sure = slot.sure && other.sure })
                b
                after
                name
                kind
                done
                is with
                | Inr (later, inB) => Inr (Both (Inr later) inB)
                | Inl now =>
                  match Map.getInsertCases joined own
                    { slot | sure = slot.sure && other.sure }
                    name
                    (sureOf kind)
                    now with
                    | Inl (here, same) =>
                      let parts: slot = sureOf kind ∧ other = sureOf kind := partsSure slot other kind hk same
                      rewrite here, parts.left then Inr (Both (Inl byComputing) (rewrite hb, parts.right))
                    | Inr before => Inl before

theorem joinOntoKeeps ∀ (slots: List (Text, Slot)) (joined b after: Kinds) (name: Text) (kind: Kind)
    (done: Kinds.joinOnto joined b slots = Ok after)
    (only: ∀ (slot: Slot) => (name, slot) ∈ slots → slot = sureOf kind)
    (other: b.get name = Some (sureOf kind))
    (some: joined.get name = Some (sureOf kind) ∨ (name, sureOf kind) ∈ slots):
    after.get name = Some (sureOf kind) :=
  match slots with
    | [] =>
      (match some with
        | Inl is => cases
        | Inr none => cases)
    | [(own, slot), ..rest] =>
      let onlyRest: ∀ (one: Slot) => (name, one) ∈ rest → one = sureOf kind := one isIn => only one (Inr isIn)
      match same: name == own with
        | True =>
          let here: name = own := cases
          let shape: slot = sureOf kind := only slot (Inl (rewrite here))
          let inB: b.get own = Some (sureOf kind) := rewrite <- here then other
          let done: Kinds.joinOnto (joined.insert own (sureOf kind)) b rest = Ok after :=
            rewrite shape, inB, sameKind kind at done then done
          let now := Map.getInsert joined own (sureOf kind)
          joinOntoKeeps rest
            (joined.insert own (sureOf kind))
            b
            after
            name
            kind
            done
            onlyRest
            other
            (Inl (rewrite here then now))
        | False =>
          let away: name ≠ own := cases
          let later: ∀ (slot: Slot) => (joined.insert own slot).get name = Some (sureOf kind)
            ∨ (name, sureOf kind) ∈ rest :=
            slot =>
              match some with
                | Inl now => Inl ((Map.getInsertOther joined own slot name away).trans now)
                | Inr (Inl this) => cases
                | Inr (Inr after) => Inr after
          match hb: b.get own with
            | None => joinOntoKeeps rest _ b after name kind done onlyRest other (later _)
            | Some found =>
              match hk: slot.kind == found.kind with
                | True => joinOntoKeeps rest _ b after name kind done onlyRest other (later _)

theorem joinSure ∀ (a b after: Kinds) (name: Text) (kind: Kind)
    (done: Kinds.join a b = Ok after)
    (is: after.get name = Some (sureOf kind)):
    a.get name = Some (sureOf kind) ∧ b.get name = Some (sureOf kind) :=
  let onlyInB := b.filter (name _ => (a.get name).isNone) |> .map (slot => { slot | sure = False })
  match joinOntoSure a.toList onlyInB b after name kind done is with
    | Inr (inA, inB) => Both (Map.memToList a name (sureOf kind) |> .forward inA) inB
    | Inl only =>
      let found :=
        (Map.getMap (b.filter (name _ => (a.get name).isNone)) name (slot => { slot | sure = False })).flipped.trans
            only
      cases

theorem joinKeeps ∀ (a b after: Kinds) (name: Text) (kind: Kind)
    (done: Kinds.join a b = Ok after)
    (inA: a.get name = Some (sureOf kind))
    (inB: b.get name = Some (sureOf kind)):
    after.get name = Some (sureOf kind) :=
  joinOntoKeeps a.toList _ b after name kind done
    (slot isIn =>
      let found := Map.memToList a name slot |> .forward isIn
      let both := inA.flipped.trans found
      cases)
    inB
    (Inr (Map.memToList a name (sureOf kind) |> .backward inA))

theorem insertKeeps ∀ (kinds: Kinds) (name to: Text) (slot: Slot) (kind: Kind)
    (is: kinds.get name = Some (sureOf kind))
    (agree: name = to → slot = sureOf kind):
    (kinds.insert to slot).get name = Some (sureOf kind) :=
  match hn: name == to with
    | True =>
      let here: name = to := cases
      rewrite here, Map.getInsert kinds to slot, agree here
    | False =>
      let away: name ≠ to := cases
      rewrite Map.getInsertOther kinds to slot name away then is

theorem insertFits ∀ (vars: Vars) (kinds: Kinds) (to: Text) (value: Value)
    (fits: Fits vars kinds):
    Fits (vars.insert to value) (kinds.insert to (sureOf value.kind)) :=
  name kind is =>
    match hn: name == to with
      | True =>
        let here: name = to := cases
        rewrite here at is then
          let found := (Map.getInsert kinds to (sureOf value.kind)).flipped.trans is
          (value, (rewrite here, Map.getInsert vars to value), cases)
      | False =>
        let away: name ≠ to := cases
        rewrite Map.getInsertOther vars to value name away then
          fits name kind ((Map.getInsertOther kinds to (sureOf value.kind) name away).flipped.trans is)

--| What the checker is sure of it stays sure of.
theorem checkKeeps ∀ (stmt: Stmt) (kinds after: Kinds) (name: Text) (kind: Kind)
    (accepted: stmt.check kinds = Ok after)
    (is: kinds.get name = Some (sureOf kind)):
    after.get name = Some (sureOf kind) :=
  match stmt with
    | Assign to value =>
      match hv: value.kind kinds with
        | Ok found =>
          match hb: kinds.get to with
            | None =>
              let same: after = kinds.insert to (sureOf found) := cases
              rewrite same then insertKeeps kinds name to (sureOf found) kind is (here => rewrite here at is then cases)
            | Some before =>
              match hk: before.kind == found with
                | True =>
                  let same: after = kinds.insert to (sureOf found) := cases
                  rewrite same then
                    insertKeeps kinds name to (sureOf found) kind is (here =>
                      rewrite here at is then
                        let found := hb.flipped.trans is
                        cases)
    | Print value => cases
    | If condition yes no =>
      match hc: expect Truths condition (condition.kind kinds) with
        | Ok _ =>
          match hy: Stmt.checkAll yes kinds with
            | Ok afterYes =>
              match hn: Stmt.checkAll no kinds with
                | Ok afterNo =>
                  joinKeeps afterYes afterNo after name kind accepted
                    (checkAllKeeps yes kinds afterYes name kind hy is)
                    (checkAllKeeps no kinds afterNo name kind hn is)
    | While condition body =>
      match hc: expect Truths condition (condition.kind kinds) with
        | Ok _ =>
          match hb: Stmt.checkAll body kinds with
            | Ok afterBody =>
              joinKeeps kinds afterBody after name kind accepted is (checkAllKeeps body kinds afterBody name kind hb is)

theorem checkAllKeeps ∀ (stmts: List Stmt) (kinds after: Kinds) (name: Text) (kind: Kind)
    (accepted: Stmt.checkAll stmts kinds = Ok after)
    (is: kinds.get name = Some (sureOf kind)):
    after.get name = Some (sureOf kind) :=
  match stmts with
    | [] => cases
    | [first, ..rest] =>
      match h: first.check kinds with
        | Ok next => checkAllKeeps rest next after name kind accepted (checkKeeps first kinds next name kind h is)

--| What a run of accepted statements may come to.
def Fine (outcome: Outcome) (after: Kinds): Prop := match outcome with
  | Finished next => Fits next.vars after
  | Stopped error _ => error = DividedByZero ∨ error = TooManyTurns

theorem fitsLess ∀ (vars: Vars) (many few: Kinds)
    (fits: Fits vars many)
    (less: ∀ (name: Text) (kind: Kind) => few.get name = Some (sureOf kind) → many.get name = Some (sureOf kind)):
    Fits vars few :=
  name kind is => fits name kind (less name kind is)

theorem fineLess ∀ (outcome: Outcome) (many few: Kinds)
    (fine: Fine outcome many)
    (less: ∀ (name: Text) (kind: Kind) => few.get name = Some (sureOf kind) → many.get name = Some (sureOf kind)):
    Fine outcome few :=
  match outcome with
    | Finished next => fitsLess next.vars many few fine less
    | Stopped _ _ => fine

theorem stmtFine ∀ (stmt: Stmt) (turns: Nat) (state: State) (kinds after: Kinds)
    (accepted: stmt.check kinds = Ok after)
    (fits: Fits state.vars kinds):
    Fine (stmt.run turns state) after :=
  match stmt with
    | Assign to value =>
      match hv: value.kind kinds with
        | Ok found =>
          let sound := exprSound value kinds state.vars found hv fits
          match hb: value.eval state.vars with
            | Err e => Inl sound
            | Ok v =>
              let same: after = kinds.insert to (sureOf found) := match hb: kinds.get to with
                | None => cases
                | Some before =>
                  match hk: before.kind == found with
                    | True => cases
              rewrite same, <- (sound: v.kind = found) then insertFits state.vars kinds to v fits
    | Print value =>
      match hv: value.kind kinds with
        | Ok found =>
          let sound := exprSound value kinds state.vars found hv fits
          match hb: value.eval state.vars with
            | Err e => Inl sound
            | Ok v => cases
    | If condition yes no =>
      match hc: expect Truths condition (condition.kind kinds) with
        | Ok _ =>
          match hy: Stmt.checkAll yes kinds with
            | Ok afterYes =>
              match hn: Stmt.checkAll no kinds with
                | Ok afterNo =>
                  let (isTruth, _) := expectFound Truths condition _ _ hc
                  let sound := exprSound condition kinds state.vars Truths isTruth fits
                  match hb: condition.eval state.vars with
                    | Err e => Inl sound
                    | Ok (Truth True) =>
                      fineLess _ afterYes after (stmtsFine yes turns state kinds afterYes hy fits) (name kind is =>
                        (joinSure afterYes afterNo after name kind accepted is).left)
                    | Ok (Truth False) =>
                      fineLess _ afterNo after (stmtsFine no turns state kinds afterNo hn fits) (name kind is =>
                        (joinSure afterYes afterNo after name kind accepted is).right)
    | While condition body =>
      match hc: expect Truths condition (condition.kind kinds) with
        | Ok _ =>
          match hb: Stmt.checkAll body kinds with
            | Ok afterBody =>
              let (isTruth, _) := expectFound Truths condition _ _ hc
              let sound := exprSound condition kinds state.vars Truths isTruth fits
              match hv: condition.eval state.vars with
                | Err e => Inl sound
                | Ok (Truth False) => fitsLess state.vars kinds after fits (name kind is =>
                  (joinSure kinds afterBody after name kind accepted is).left)
                | Ok (Truth True) =>
                  match turns with
                    | Zero => Inr byComputing
                    | Succ fewer =>
                      let fine := stmtsFine body fewer state kinds afterBody hb fits
                      match Stmt.runAll body fewer state with
                        | Stopped _ _ => fine
                        | Finished next =>
                          stmtFine
                            (While condition body)
                            fewer
                            next
                            kinds
                            after
                            (rewrite hc, hb then accepted)
                            (fitsLess next.vars afterBody kinds fine (name kind is =>
                              checkAllKeeps body kinds afterBody name kind hb is))

theorem stmtsFine ∀ (stmts: List Stmt) (turns: Nat) (state: State) (kinds after: Kinds)
    (accepted: Stmt.checkAll stmts kinds = Ok after)
    (fits: Fits state.vars kinds):
    Fine (Stmt.runAll stmts turns state) after :=
  match stmts with
    | [] => cases
    | [first, ..rest] =>
      match h: first.check kinds with
        | Ok next =>
          let fine := stmtFine first turns state kinds next h fits
          match first.run turns state with
            | Stopped _ _ => fine
            | Finished middle => stmtsFine rest turns middle next after accepted fine

theorem emptyFits ∀ (vars: Vars): Fits vars Map.empty := name kind is => cases

theorem checkedProgramNeverGoesWrong: CheckedProgramNeverGoesWrong :=
  program kinds turns error printed accepted stopped =>
    let all := stmtsFine program turns State.start Map.empty kinds accepted (emptyFits _)
    let fine: Fine (Stopped error printed) kinds := (rewrite stopped at all then all)
    fine
