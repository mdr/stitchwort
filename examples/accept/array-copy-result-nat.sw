-- A call whose result type holds no array holds nothing of what it was
-- given, so passing the record to it before the change doesn't make the
-- change copy: no `W-ARRAY-COPY` (docs/codes/W-ARRAY-COPY.md).
import Std (Array, Nat)

type Game = { turn: Nat, last: Nat, lastSeen: Array Nat }

def Game.say (game: Game) (number: Nat): Game := match game with
  | { turn, last, lastSeen } => { turn = turn + 1, last = number, lastSeen = lastSeen.set last turn }

def Game.peek (game: Game): Nat := game.turn + game.lastSeen.getOr game.last 0

def Game.ignore (game: Game): Nat := 7

def sayPeek (game: Game): Game := (let r := game.peek; game.say r)

def sayIgnore (game: Game): Game := (let r := game.ignore; game.say r)

-- A result passed on through a callback: the lambda's number is a `Nat`.
def sayAll (game: Game) (count: Nat): Game := Nat.iterate count (g => g.say g.peek) game
