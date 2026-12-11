-- expect-warning: W-ARRAY-COPY
-- A call whose result type holds an array may hold the record's: here it
-- returns the record itself, so the change after it copies
-- (docs/codes/W-ARRAY-COPY.md). `array-copy-result-nat.sw` is the same
-- shape with a `Nat` result.
import Std (Array, Nat)

type Game = { turn: Nat, last: Nat, lastSeen: Array Nat }

def Game.say (game: Game) (number: Nat): Game := match game with
  | { turn, last, lastSeen } => { turn = turn + 1, last = number, lastSeen = lastSeen.set last turn }

def Game.same (game: Game): Game := game

def sayKept (game: Game): Game := (let kept := game.same; game.say kept.turn)
