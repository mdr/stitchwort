--| `Entropy`: random bytes that nobody can guess, from the system's own
--| source, as an ability: for a nonce, a session's identifier, a key. Not
--| [`Random`], whose numbers follow from a seed and are for games and
--| tests.
--|
--|   import Std (Bytes, Entropy, IO)
--|
--|   def main (): {IO} () :=
--|     match Entropy.system (() => Entropy.bytes 16) with
--|       | Some bytes => IO.print "${bytes.length} random bytes"
--|       | None => IO.print "the system gave none"
--|
--| A function that needs them says `{Entropy}` in its row; `main` puts the
--| system's source on with [`Entropy.system`], and a test puts on bytes it
--| chose, [`Entropy.predictable`], so that what it checks is the same each
--| run.
-- docs/proposals/service-crypto.md §1.4; the host's row is `entropy.bytes`
-- (crates/rt/src/host/table.rs).

ability Entropy where
  bytes: Nat → {Entropy} Option Bytes -- that many random bytes, at most 1,024 a call; `None` if the system can't give them, never fewer or weaker ones

--| Runs `prog` on the system's source of randomness: the kernel's generator
--| (`/dev/urandom`) for a program run natively, and the platform's
--| `crypto.getRandomValues` under `--js`. `None` for more than 1,024 bytes
--| at once, where the source can't be read, in the playground's own runner,
--| and under [`IO.simulate`].
def Entropy.system (prog: () → {Entropy, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Entropy.bytes count, resume =>
      resume
        (match IO.host ("entropy.bytes", Host.Wire.Number (OfNat count)) with
          | Host.Wire.Bytes bytes => if bytes.length == count then Some bytes else None
          | _ => None)

--| The `count` numbers from `from` on, each wrapped to a byte.
def Entropy.run (from count: Nat): Bytes := Bytes.fromNats (List.range from (from + count))

--| Runs `prog` on bytes that count up from `start`, wrapping at 256, each
--| call carrying on where the last stopped: nothing random about them, so
--| a test's run is the same every time. Never for a real program.
def Entropy.predictable (start: Nat) (prog: () → {Entropy | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Entropy.bytes count, resume => next => resume (Some (Entropy.run next count)) (next + count)
  run start

--| Runs `prog` where the system gives no random bytes: every call is `None`.
def Entropy.none (prog: () → {Entropy | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Entropy.bytes _, resume => resume None

--| Where random bytes come from, as a value: `source asked count` is the
--| answer to a call for `count` bytes that comes after `asked` others, so the
--| first call's is `source 0 count`. For [`Entropy.given`].
def Entropy.Source: Type := (asked: Nat) → (count: Nat) → Option Bytes

--| [`Entropy.given`] from the middle of a program that has made `asked` calls.
def Entropy.givenFrom (source: Entropy.Source) (asked: Nat) (prog: () → {Entropy | e} a): {e} a :=
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Entropy.bytes count, resume => soFar => resume (source soFar count) (soFar + 1)
  run asked

--| Runs `prog` on the answers `source` gives, for a statement about a program
--| that needs random bytes: said for every `source`, it is about whatever the
--| system may give, `None` included. For a handler of a service there is
--| [`Sql.outcomeFrom`].
--|
--| A `source` may give more or fewer bytes than were asked for, which
--| [`Entropy.system`] never does. A proof that needs the right number takes it
--| of the source: `(fair: ∀ (asked count: Nat) (bytes: Bytes) => source asked
--| count = Some bytes → bytes.length = count)`.
def Entropy.given (source: Entropy.Source) (prog: () → {Entropy | e} a): {e} a := Entropy.givenFrom source 0 prog

test "Entropy.predictable: each call carries on, and wraps" :=
  Entropy.predictable 254 (() => (Entropy.bytes 3, Entropy.bytes 2))
    == (Some (Bytes.fromNats [254, 255, 0]), Some (Bytes.fromNats [1, 2]))

test "Entropy.none and IO.simulate: no bytes" :=
  Entropy.none (() => Entropy.bytes 4) == None
    ∧ (IO.simulate [] (() => Entropy.system (() => Entropy.bytes 4))).snd == None

test "Entropy.given: each call has the next answer, and a refused one counts" :=
  let source: Entropy.Source := asked count => if asked == 1 then None else Some (Bytes.fromNats [asked, count])
  Entropy.given source (() => (Entropy.bytes 3, Entropy.bytes 2, Entropy.bytes 4))
    == (Some (Bytes.fromNats [0, 3]), None, Some (Bytes.fromNats [2, 4]))
