-- MemoryGame.lean written as the Stitchwort program is (SW-7482): a `Game` structure rebuilt each
-- turn by `Nat.iterate` over a function, with the reply worked out by a helper handed the game.
structure Game where
  turn : Nat
  last : Nat
  lastSeen : Array Nat

def Game.say (game : Game) (number : Nat) : Game :=
  match game with
  | { turn, last, lastSeen } => { turn := turn + 1, last := number, lastSeen := lastSeen.set! last turn }

def Game.reply (game : Game) : Nat :=
  let before := game.lastSeen[game.last]!
  if before == 0 then 0 else game.turn - before

def nextAfter (starting : Array Nat) (count : Nat) (game : Game) : Nat :=
  if game.turn < count then starting[game.turn]! else game.reply

/-- `f` applied `count` times, as Stitchwort's `Nat.iterate`; marked as a library author would. -/
@[specialize] def iterate (f : α → α) : Nat → α → α
  | 0, a => a
  | n + 1, a => iterate f n (f a)

def numberSpoken (starting : Array Nat) (turn : Nat) : Nat :=
  match turn with
  | 0 => 0
  | later + 1 =>
    let count := starting.size
    let room := turn + starting.foldl max 0 + 1
    (iterate (fun game => game.say (nextAfter starting count game)) later
      { turn := 1, last := starting[0]!, lastSeen := Array.replicate room 0 : Game }).last

def main (args : List String) : IO Unit := do
  let turns ← match args with
    | [] => pure 30000000
    | [text] => match text.toNat? with
      | some turns => pure turns
      | none => throw (IO.userError "expected no arguments, or the number of turns for part 2")
    | _ => throw (IO.userError "expected no arguments, or the number of turns for part 2")
  let stdin ← IO.getStdin
  let starting := (← stdin.readToEnd).trimAscii.toString.splitOn "," |>.map String.toNat! |>.toArray
  IO.println s!"Part 1: {numberSpoken starting 2020}"
  IO.println s!"Part 2: {numberSpoken starting turns}"
