-- The pure model that a serializable, re-run transaction lets a proof use
-- (SW-7966): the transactions that were saved, as functions of the state,
-- one after another in the order the server chose.
--
--   $ stitchwort check model.sw
import Std (Bool, List, Nat)

--| What a history leaves behind. `saved` names the transactions whose
--| `COMMIT` was answered, in the server's order, which need not be the
--| order they began or ended in; `run` is each one's body as a function of
--| the state it reads. A run that was taken back isn't in the list, however
--| far it got.
def serial (run: b → s → s) (start: s): (saved: List b) → s
  | [] => start
  | [body, ..rest] => serial run (run body start) rest

--| A rule that every body keeps when it runs alone holds after any history,
--| whatever order the server chose.
theorem serialKeeps ∀ (run: b → s → s) (rule: s → Prop)
    (each: ∀ (body: b) (state: s) => rule state → rule (run body state)) (saved: List b) (start: s) (holds: rule start):
    rule (serial run start saved) :=
  match saved with
    | [] => holds
    | [body, ..rest] => serialKeeps run rule each rest (run body start) (each body start holds)

--| The last seat: an event's seats and how many are taken.
type Event = { seats: Nat, taken: Nat }

--| A booking's body: it reads the count, and writes only if there is room.
def book (ask: ()) (event: Event): Event :=
  if event.taken < event.seats then { event | taken = event.taken + 1 } else event

theorem bookKeeps ∀ (ask: ()) (event: Event)
    (fits: event.taken ≤ event.seats):
    (book ask event).taken ≤ (book ask event).seats :=
  match room: event.taken < event.seats with
    | True => arithmetic
    | False => fits

--| However many bookings are saved, and in whatever order, no event is
--| overbooked.
theorem neverOverbooked ∀ (asks: List ()) (event: Event)
    (fits: event.taken ≤ event.seats):
    (serial book event asks).taken ≤ (serial book event asks).seats :=
  serialKeeps book (event => event.taken ≤ event.seats) bookKeeps asks event fits
