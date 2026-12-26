import Http.Method (Get)
import Http.Fit (Fits, Refused)

--| Facts about a path that holds a record ([`Http.RecordPath`]).
--|
--| **A link reads back as the record it was written from.** For a path
--| written out it is proved by its holes' own laws, once the `Option`s are
--| taken apart: [`Http.Tests.windowReadsBack`] does it for every record of
--| one path. For any path at all it goes a hole at a time:
--| [`Http.RecordPath.withReadsBack`] for each `.hole`, `.query`, `.body`
--| and `.with`, [`Http.RecordPath.atReadsBack`] for each `.at`, and
--| [`Http.RecordPath.pathReadsBack`] at the end, where the record made of
--| the values is the one the link was written from.
--|
--| **A record path that refuses nothing** is proved so as another path is
--| ([`Http.Path.Quiet`]), for [`Http.Route.onQuietKeeps`].
-- A file of its own, so that programs using `Http` don't check these
-- proofs.

--| One more hole reads back: where the holes so far read the record's own
--| values (`again`) from the request, and the next reads its field's, all
--| of them read the record's own values.
theorem Http.RecordPath.withReadsBack ∀ (record: Http.RecordPath row (a → f)) (of: FieldOf row a) (path: Http.Path a)
    (r: row) (request: Http.Request) (segments middle rest: List Text)
    (before: record.read request segments = Fits (record.again r, middle))
    (next: path.read request middle = Fits (of.get r, rest)):
    (record.with of path).read request segments = Fits ((record.with of path).again r, rest) :=
  rewrite before, next

--| A fixed segment changes nothing of what is read.
theorem Http.RecordPath.atReadsBack ∀ (record: Http.RecordPath row f) (segment: Text)
    [auto whole: Http.Link.segmentFaults segment = []]
    (r: row) (request: Http.Request) (segments rest: List Text)
    (before: record.read request segments = Fits (record.again r, [segment, ..rest])):
    (record.at segment).read request segments = Fits ((record.at segment).again r, rest) :=
  rewrite before, DecEq.refl segment

--| The path reads the record back where its holes read the record's own
--| values.
theorem Http.RecordPath.pathReadsBack ∀ (record: Http.RecordPath row row)
    [auto whole: Http.RecordPath.Whole row record.again]
    (r: row) (request: Http.Request) (segments rest: List Text)
    (before: record.read request segments = Fits (record.again r, rest)):
    record.path.read request segments = Fits (r, rest) :=
  calc record.read request segments
    _ = Fits (record.again r, rest) := before
    _ = Fits (r, rest) := Eq.cong (made => Fits (made, rest)) (whole.same r)

--| Before its first hole a record path refuses nothing.
theorem Http.Path.ofQuiet ∀ (make: f) (request: Http.Request) (segments: List Text) (error: Http.ApiError):
    (Http.Path.of make: Http.RecordPath row f).read request segments ≠ Refused error :=
  refused => cases

--| A record path that refuses nothing, with one more field from a path
--| that refuses nothing ([`Http.Path.ofHoleQuiet`] for a `.hole`), refuses
--| nothing.
theorem Http.RecordPath.withQuiet ∀ (record: Http.RecordPath row (a → f)) (of: FieldOf row a) (path: Http.Path a)
    (never: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) => record.read request segments
      ≠ Refused error)
    (quiet: Http.Path.Quiet a path)
    (request: Http.Request) (segments: List Text) (error: Http.ApiError):
    (record.with of path).read request segments ≠ Refused error :=
  refused =>
    match quiet with
      | Http.Path.Quiet.Silent pathNever =>
        match one: record.read request segments, refused with
          | Fits (make, rest), refused =>
            match two: path.read request rest, refused with
              | Fits _, refused => cases
              | Refused found, refused => (pathNever request rest found two).impossible
              | Http.Fit.NoFit, refused => cases
          | Refused found, refused => (never request segments found one).impossible
          | Http.Fit.NoFit, refused => cases

--| The same with a fixed segment after it.
theorem Http.RecordPath.atQuiet ∀ (record: Http.RecordPath row f) (segment: Text)
    [auto whole: Http.Link.segmentFaults segment = []]
    (never: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) => record.read request segments
      ≠ Refused error)
    (request: Http.Request) (segments: List Text) (error: Http.ApiError):
    (record.at segment).read request segments ≠ Refused error :=
  refused =>
    match one: record.read request segments, refused with
      | Fits (make, rest), refused =>
        match two: (Http.Path.from segment).reads request rest, refused with
          | Fits _, refused => cases
          | Refused found, refused =>
            (Http.FixedPath.readsNeverRefuses (Http.Path.from segment) request rest found two).impossible
          | Http.Fit.NoFit, refused => cases
      | Refused found, refused => (never request segments found one).impossible
      | Http.Fit.NoFit, refused => cases

--| A path made of a record path that refuses nothing is a
--| [`Http.Path.Quiet`].
theorem Http.RecordPath.pathQuiet ∀ (record: Http.RecordPath row row)
    [auto whole: Http.RecordPath.Whole row record.again]
    (never: ∀ (request: Http.Request) (segments: List Text) (error: Http.ApiError) => record.read request segments
      ≠ Refused error):
    Http.Path.Quiet row record.path :=
  Http.Path.Quiet.Silent never

type Http.Tests.Window = { team: Nat, limit: Option Nat, skip: Option Nat }

def Http.Tests.Paths.window: Http.Path Http.Tests.Window :=
  Http.Path.of (team limit skip => { team, limit, skip })
    |> .at "teams"
    |> .hole .team (Http.Hole.nat "id")
    |> .query .limit (Http.Hole.nat "limit")
    |> .query .skip (Http.Hole.nat "skip")
    |> .path

--| Every window's link reads back as that window: `limit` and `skip`, two
--| numbers side by side, are never taken for each other.
theorem Http.Tests.windowReadsBack ∀ (window: Http.Tests.Window):
    let request := Http.Request.printed Get Http.Tests.Paths.window window
    Http.Tests.Paths.window.read request request.path = Fits (window, []) :=
  match window with
    | { team, limit = None, skip = None } => rewrite Http.Hole.natReadShow "id" team
    | { team, limit = None, skip = Some skip } =>
      rewrite Http.Hole.natReadShow "id" team, Http.Hole.natReadShow "skip" skip
    | { team, limit = Some limit, skip = None } =>
      rewrite Http.Hole.natReadShow "id" team, Http.Hole.natReadShow "limit" limit
    | { team, limit = Some limit, skip = Some skip } =>
      rewrite Http.Hole.natReadShow "id" team, Http.Hole.natReadShow "limit" limit, Http.Hole.natReadShow "skip" skip
