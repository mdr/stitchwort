-- What a pass that carries a loop's record as its fields would make of memory-game
-- (docs/proposals/loop-records.md), written by hand from ../SW-7482-probes/mg-m2.sw: the loop takes
-- `Game`'s three fields, and the helper `nextAfter`, which only takes a game apart, takes them too.
-- 10.24 G instructions against the day's 12.95 (SW-7484).
import Std (Array, Fail, IO, List, Nat, NonEmptyList, Parse)

def main(): {IO, Fail} () :=
  let turns := turnsFrom IO.args()
  let starting := parseStarting IO.readAll()
  IO.print "Part 1: ${starting.numberSpoken 2020}"
  IO.print "Part 2: ${starting.numberSpoken turns}"

def turnsFrom (args: List Text): {Fail} Nat :=
  let usage := "expected no arguments, or the number of turns for part 2"
  match args with
    | [] => 30000000
    | [turnsText] => Fail.need turnsText.toNat usage
    | _ => Fail.fail usage

type Starting = { numbers: NonEmptyList Nat }

def starting(): {Parse Char} Starting := { numbers = Parse.sepBy1 Parse.nat (() => Parse.char ',') }

def parseStarting (input: Text): {Fail} Starting := Parse.all input starting

--| The game after some turns: the turn just taken (from 1), the number
--| spoken on it, and by number, the latest earlier turn that spoke it, or 0
--| if none did. Turns count from 1, so 0 is never a turn.
type Game = { turn: Nat, last: Nat, lastSeen: Array Nat }

--| After the first turn, which says `first`, with room for the numbers below `room`.
def Game.begin (room first: Nat): Game := { turn = 1, last = first, lastSeen = Array.replicate (count := room) 0 }

def Game.say (game: Game) (number: Nat): Game := match game with
  | { turn, last, lastSeen } => { turn = turn + 1, last = number, lastSeen = lastSeen.set last turn }

--| What the rules say after the last number: 0 if it was new, else how
--| many turns ago it was spoken before.
def Game.reply (game: Game): Nat :=
  let before := game.lastSeen.getOr game.last 0
  if before == 0 then 0 else game.turn - before

--| What the next turn says: the next starting number while there is one,
--| then the rules' reply. `count` is the number of starting numbers; the
--| game loop passes it in, so a turn does not count the list again.
def Starting.nextAfter (starting: Starting) (count: Nat) (game: Game): Nat :=
  if game.turn < count then starting.numbers.getOr game.turn 0 else game.reply

def Starting.nextFields (starting: Starting) (count turn last: Nat) (lastSeen: Array Nat): Nat :=
  if turn < count then starting.numbers.getOr turn 0
  else
    let before := lastSeen.getOr last 0
    if before == 0 then 0 else turn - before

def Starting.next (starting: Starting) (game: Game): Nat := starting.nextAfter starting.numbers.length game

def Starting.room (starting: Starting) (turns: Nat): Nat := turns + starting.numbers.maximum + 1

def Starting.numberSpoken (starting: Starting) (turn: Nat): Nat := match turn with
  | Zero => 0
  | Succ later =>
    let count := starting.numbers.length
    let game := Game.begin (starting.room turn) starting.numbers.head
    Starting.loop starting count later game.turn game.last game.lastSeen |> .last

def Starting.loop (starting: Starting) (count: Nat): (left turn last: Nat) → (lastSeen: Array Nat) → Game
  | Zero, turn, last, lastSeen => { turn, last, lastSeen }
  | Succ left, turn, last, lastSeen =>
    let number := starting.nextFields count turn last lastSeen
    Starting.loop starting count left (turn + 1) number (lastSeen.set last turn)
