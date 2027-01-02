-- Invitations by a token, of which the database keeps only the hash: a rule
-- kept by handlers that ask for random bytes, in a service that reads the clock
-- too (SW-8467). signing-in.sw, of the guide, has a service that doesn't.
import Std (Clock, Crypto, Duration, Entropy, Fail, Http, Instant, List, Nat, Option, Result, Sql, Text, Throw, Void)
import Std.Http (ApiError, Response, Status)
import Std.Sql.Way (Kept)

@[sql]
type Team = { id: Nat, name: Text }

--| `tokenHash` is the SHA-256 of the token in the invitation's link.
@[sql]
type Invitation = { id: Nat, team: Nat, tokenHash: Text, until: Instant }

type Club = { teams: List Team, invitations: List Invitation }

def Teams.table: Sql.Table Club Team := Sql.table .teams (key := .id) |> .withMade .id

def Invitations.table: Sql.Table Club Invitation :=
  Sql.table .invitations (key := .id) |> .withMade .id |> .withUnique .tokenHash

def teamById (id: Nat): Sql.Query Club Team := Teams.table.all |> .whereIs .id id

def newInvitation (team: Nat) (tokenHash: Text) (until: Instant): Sql.Add Club :=
  Invitations.table.add (id => { id, team, tokenHash, until })

def newToken (): {Entropy, Fail} Text := Crypto.hex ((Entropy.bytes 32).orFail "the system gives no random bytes")

--| Invites somebody to a team for a week. The answer is the only time the token
--| is shown.
def invited (team: Nat): {Clock, Entropy, Sql Club, Fail, Throw ApiError} Response :=
  let token := newToken ()
  let until := (Clock.now ()).plus (Duration.ofMinutes 10080)
  Sql.transaction (busy := Http.busy) (() =>
    let Some _ := (teamById team).first.fetch else Http.refuse Status.notFound "no_such_team" "no team has that number"
    match (newInvitation team (Crypto.sha256Hex token) until).save with
      | Ok _ => Http.ok token
      | Err _ => Http.refuse Status.conflict "not_invited" "the invitation could not be made")

def newHash (id: Nat) (tokenHash: Text): Sql.Write Club :=
  Invitations.table.set [Sql.to .tokenHash tokenHash] .id (Sql.is id)

--| Gives an invitation another token, so that the old link is of no use.
def renewed (id: Nat): {Entropy, Sql Club, Fail, Throw ApiError} Response :=
  let token := newToken ()
  match (newHash id (Crypto.sha256Hex token)).save with
    | Ok _ => Http.ok token
    | Err _ => Http.refuse Status.conflict "not_renewed" "the invitation could not be renewed"

def lapse (now: Instant): Sql.Write Club := Invitations.table.delete .until (Sql.atMost now)

--| Forgets the invitations whose time is over.
def lapsed (): {Clock, Sql Club, Fail, Throw ApiError} Response := match (lapse (Clock.now ())).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.conflict "not_lapsed" "the invitations are in use"

def newTeam (name: Text): Sql.Add Club := Teams.table.add (id => { id, name })

def founded (name: Text): {Sql Club, Fail, Throw ApiError} Response := match (newTeam name).save with
  | Ok _ => Http.noContent
  | Err _ => Http.refuse Status.conflict "not_founded" "the team could not be added"

type Ask =
  | Invite (team: Nat)
  | Renew (invitation: Nat)
  | Lapse
  | Found (name: Text)

def answer: Ask → {Clock, Entropy, Sql Club, Fail, Throw ApiError} Response
  | Invite team => invited team
  | Renew invitation => renewed invitation
  | Lapse => lapsed ()
  | Found name => founded name

--| Every invitation is to a team there is.
def Club.Homed (club: Club): Prop := ∀ (one ∈ club.invitations) => ∃ (team ∈ club.teams) => team.id = one.team

theorem newInvitationHomed ∀ (club after: Club) (home: Team) (team id: Nat) (hash: Text)
    (until: Instant) (before: club.Homed)
    (there: home ∈ club.teams ∧ home.id = team) (done: (newInvitation team hash until).Allows club (Ok (id, after))):
    after.Homed :=
  rewrite (newInvitation team hash until).savedIs club id after done then
    (one member =>
      match member with
        | Inl isNew => Witness home (there.left, rewrite <- isNew then there.right)
        | Inr old => before one old)

theorem newHashHomed ∀ (club after: Club) (id: Nat) (hash: Text) (before: club.Homed)
    (done: (newHash id hash).apply club = Ok after):
    after.Homed :=
  rewrite (newHash id hash).savedIs club after done then
    (one member =>
      match List.memMapIf _ _ _ one member with
        | (old, there, Inl (_, same)) => rewrite same then before old there
        | (old, there, Inr (_, same)) => rewrite same then before old there)

theorem lapseHomed ∀ (club after: Club) (now: Instant) (before: club.Homed)
    (done: (lapse now).apply club = Ok after):
    after.Homed :=
  rewrite (lapse now).savedIs club after done then (one member => before one (List.memFilterElim _ _ member).left)

theorem newTeamHomed ∀ (club after: Club) (name: Text) (id: Nat)
    (before: club.Homed) (done: (newTeam name).Allows club (Ok (id, after))):
    after.Homed :=
  rewrite (newTeam name).savedIs club id after done then
    (one member => match before one member with | Witness team (there, same) => Witness team (Inr there, same))

--| Inviting keeps the rule, whatever the time and whatever the system gives for
--| a token, no bytes included.
theorem invitedKeeps ∀ (club: Club) (way: Sql.Way) (now: Instant) (source: Entropy.Source)
    (team: Nat) (before: club.Homed):
    Sql.keeps Club.Homed club way (Sql.outcomeAtFrom now source (() => invited team)) :=
  let (closed, same) := Sql.Closed.aroundIs
  match source 0 32 with
    | None => before
    | Some bytes =>
      let hash := Crypto.sha256Hex (Crypto.hex bytes)
      let until := now.plus (Duration.ofMinutes 10080)
      rewrite same then
        match found: (teamById team).first.means way club with
          | None => before
          | Some home =>
            match ran: (newInvitation team hash until).onModel way.asked club with
              | Err _ => before
              | Ok (id, after) =>
                newInvitationHomed club after home team id hash until before
                  (Teams.table.all.firstWhereIs .id team way club home found)
                  (Sql.Add.onModelSaved _ way.asked club after id ran)

--| So does renewing, which only asks for random bytes: the proof is the one it
--| would have in a service that never reads the clock.
theorem renewedKeeps ∀ (club: Club) (way: Sql.Way) (now: Instant) (source: Entropy.Source)
    (id: Nat) (before: club.Homed):
    Sql.keeps Club.Homed club way (Sql.outcomeAtFrom now source (() => renewed id)) :=
  match source 0 32 with
    | None => before
    | Some bytes =>
      match done: (newHash id (Crypto.sha256Hex (Crypto.hex bytes))).apply club with
        | Err _ => before
        | Ok after => newHashHomed club after id _ before done

theorem lapsedKeeps ∀ (club: Club) (way: Sql.Way) (now: Instant) (before: club.Homed):
    Sql.keeps Club.Homed club way (Sql.outcomeAt now lapsed) :=
  match done: (lapse now).apply club with
    | Err _ => before
    | Ok after => lapseHomed club after now before done

theorem foundedKeeps ∀ (club: Club) (way: Sql.Way) (name: Text) (before: club.Homed):
    Sql.keeps Club.Homed club way (Sql.outcome (() => founded name)) :=
  match ran: (newTeam name).onModel way club with
    | Err _ => before
    | Ok (id, after) => newTeamHomed club after name id before (Sql.Add.onModelSaved _ way club after id ran)

--| Whatever is asked: a theorem about a handler that asks for no random bytes,
--| or doesn't read the clock either, serves as it is.
theorem everyAskKeeps ∀ (club: Club) (way: Sql.Way) (now: Instant) (source: Entropy.Source)
    (ask: Ask) (before: club.Homed):
    Sql.keeps Club.Homed club way (Sql.outcomeAtFrom now source (() => answer ask)) :=
  match ask with
    | Invite team => invitedKeeps club way now source team before
    | Renew invitation => renewedKeeps club way now source invitation before
    | Lapse => Sql.keepsAtWithEntropy (lapsedKeeps club way now before)
    | Found name => Sql.keepsWithClockAndEntropy (foundedKeeps club way name before)

--| However many come at once: each at a time of its own, with bytes of its own.
theorem everyMixtureKeeps ∀ (club: Club) (turns: List (Sql.Turn (Instant, Entropy.Source, Ask))) (before: club.Homed):
    (Sql.mixed ((now, source, ask) => Sql.outcomeAtFrom now source (() => answer ask)) club turns).now.Homed :=
  Sql.everyMixtureKeeps Club.Homed _ club turns
    ((now, source, ask) way club before => everyAskKeeps club way now source ask before)
    before

theorem emptyHomed: ({ teams = [], invitations = [] }: Club).Homed := (one none => Void.impossible none)

test "the database has the hash of the token the invitation shows, and nothing if there were no bytes" :=
  let club: Club := { teams = [{ id = 1, name = "chess" }], invitations = [] }
  let now := Instant.ofMillis 0
  let bytes: Entropy.Source := asked count => Some (Entropy.run asked count)
  let ran := (source: Entropy.Source) => Sql.onModel club Kept (Sql.outcomeAtFrom now source (() => invited 1))
  let shown := Crypto.hex (Entropy.run (from := 0) (count := 32))
  (ran bytes).fst.invitations.map .tokenHash == [Crypto.sha256Hex shown]
    ∧ (ran (asked count => None)).fst.invitations.isEmpty
