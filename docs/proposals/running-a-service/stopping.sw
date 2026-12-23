-- Stopping a service, as ../running-a-service.md proposes it: an ability the
-- serving loop asks between requests, its fakes, and tests that a loop which
-- asks it finishes the request in hand and takes no more. All of it is
-- today's language; the real handler (in the comment) needs `IO.host`.
namespace Probe

import Std (List, Nat)

--| Whether the service has been asked to stop (a SIGTERM, Ctrl-C).
ability Stopping where
  asked: () → {Stopping} Bool

-- Proposed, in std beside `Net`:
--   def Stopping.real (graceMillis: Nat) (prog: () → {Stopping | e} a): {IO | e} a :=
--     let _ := IO.host ("stop.heed", Number graceMillis)
--     handle prog() with
--       | return result => result
--       | Stopping.asked _, resume => resume ((IO.host ("stop.asked", Absent)).asNat == 1)

--| A service nobody stops.
def Stopping.never (prog: () → {Stopping | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Stopping.asked _, resume => resume False

--| A service asked to stop while its request number `during` (from 0) is in
--| hand: the question after each earlier request is answered no.
def Stopping.duringRequest (during: Nat) (prog: () → {Stopping | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Stopping.asked _, resume => asks => resume (asks ≥ during) (asks + 1)
  run 0

--| The serving loop's shape: answer a request, then ask whether to go on.
--| The requests not answered are what a real service leaves to the next copy.
def serveUntilStopped (respond: Nat → Nat): (waiting: List Nat) → {Stopping} List Nat
  | [] => []
  | [request, ..rest] =>
    let answer := respond request
    if Stopping.asked () then [answer] else [answer, ..serveUntilStopped respond rest]

test "nobody stops it: every request is answered" :=
  Stopping.never (() => serveUntilStopped (n => n * 2) [1, 2, 3]) == [2, 4, 6]

test "asked to stop during the second request: that one is finished, the third never starts" :=
  Stopping.duringRequest 1 (() => serveUntilStopped (n => n * 2) [1, 2, 3]) == [2, 4]
