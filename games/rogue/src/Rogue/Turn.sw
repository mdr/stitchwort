--| One turn of the game: the player acts on a command, then each monster
--| acts. `step` is the whole turn; `resolve` is the same turn with its rolls
--| already made, which is what the proofs are about.

namespace Rogue
import Std (Emit, List, Text)

--| One turn. It draws one random number and makes all the turn's rolls from it.
def step (state: State) (command: Command): {Random} State :=
  let dice: Dice := { seed = next() }
  resolve dice state command

--| A turn with its rolls made. Once the game is over, nothing changes.
--| Drinking with no potions, or `>` away from the stairs, takes no time.
def resolve (dice: Dice) (state: State) (command: Command): State := match state.phase with
  | Playing =>
    match command with
      | Quit => { state | phase = GaveUp, message = "You give up." }
      | Wait => monstersTurn dice { state | message = "You wait." }
      | Move direction => monstersTurn dice (playerMoves dice state direction)
      | Drink =>
        if state.potions == 0 then { state | message = "You have no potions." } else monstersTurn dice (drink state)
      | Descend =>
        if isStairs state.level state.player then descend dice state
        else { state | message = "There are no stairs here." }
  | _ => state

--| The player steps one cell, or attacks the monster standing there.
def playerMoves (dice: Dice) (state: State) (direction: Direction): State :=
  let target := state.player.toward direction
  match monsterAt target state.monsters with
    | Some monster => attack dice state monster
    | None => if isWall state.level target then { state | message = "A wall blocks your way." } else enter state target

--| The player's blow.
def attack (dice: Dice) (state: State) (monster: Monster): State :=
  let damage := 2 + dice.upTo 0 (state.strength - 2)
  let survivors := state.monsters |> .map (wound monster.position damage) |> .filter (other => other.hitPoints > 0)
  let message :=
    if damage < monster.hitPoints then "You hit the ${monster.kind.name} for ${damage}."
    else "You kill the ${monster.kind.name}!"
  { state | monsters = survivors, message }

--| The damage done to whichever monster stands on `target`.
def wound (target: Position) (damage: Nat) (monster: Monster): Monster :=
  if monster.position == target then { monster | hitPoints = monster.hitPoints - damage } else monster

--| The player walks onto a free cell, picking up anything lying there.
def enter (state: State) (target: Position): State :=
  let moved := { state | player = target, message = "" }
  match itemAt target state.items with
    | Some item => pickUp { moved | items = state.items.filter (.position ≠ target) } item.loot
    | None => moved

def pickUp (state: State) (loot: Loot): State := match loot with
  | Potion => { state | potions = state.potions + 1, message = "You pick up a potion." }
  | Sword =>
    let strength := state.strength + swordBonus
    { state | strength, message = "You wield a sharper sword: your blows now do up to ${strength}." }
  | Amulet => { state | phase = Won, message = "You take the amulet. You win!" }

def drink (state: State): State := { state |
  potions = state.potions - 1,
  hitPoints = healed state.hitPoints,
  message = "You drink a potion and feel better."
}

def healed (hitPoints: Nat): Nat :=
  if hitPoints + potionStrength ≤ maxHitPoints then hitPoints + potionStrength else maxHitPoints

--| Down the stairs: the next level is made now, from the turn's dice.
--
-- The generator is opaque, so no proof about a turn looks inside it.
def descend (dice: Dice) (state: State): State :=
  let plan := Random.withSeed dice.seed (() => generateLevel (state.level.depth + 1))
  let arrived := arrive state plan
  { arrived | turn = state.turn + 1, message = "You go down the stairs to level ${plan.level.depth}." }

--| After the player, the monsters' turn, unless the game is over.
def monstersTurn (dice: Dice) (state: State): State := match state.phase with
  | Playing =>
    let acted := Emit.toList (() => actAll dice state.level state.player 0 { moved = [], damage = 0 } state.monsters)
    let outcome := acted.snd
    let hitPoints := state.hitPoints - outcome.damage
    let events := Text.join ([state.message, ..acted.fst] |> .filter (≠ "")) ' '
    let message := if hitPoints == 0 then "${events} You die..." else events
    let phase := if hitPoints == 0 then Died else Playing
    { state | monsters = outcome.moved, hitPoints, turn = state.turn + 1, message, phase }
  | _ => { state | turn = state.turn + 1 }

--| The monsters' turn so far: those that have acted, and the damage they
--| have done. What happened is emitted, not kept here.
type Outcome = { moved: List Monster, damage: Nat }

--| One more monster has acted: where it ended up, and the damage it did.
def Outcome.add (outcome: Outcome) (monster: Monster) (damage: Nat): Outcome :=
  { moved = outcome.moved ++ [monster], damage = outcome.damage + damage }

--| Each monster in turn attacks the player if it's next to them, and
--| otherwise moves. `index` numbers the monsters, to give each its own rolls.
--| Each attack is emitted as a line of text.
def actAll (dice: Dice) (level: Level) (player: Position) (index: Nat) (outcome: Outcome):
    List Monster → {Emit Text} Outcome
  | [] => outcome
  | [monster, ..waiting] =>
    if monster.position.isNextTo player then
      let damage := 1 + dice.upTo (3 * index + 1) (monster.kind.strength - 1)
      Emit.emit "The ${monster.kind.name} hits you for ${damage}."
      actAll dice level player (index + 1) (outcome.add monster damage) waiting
    else
      let destination :=
        pickFree level (monsterChoices dice index player monster) player (outcome.moved ++ waiting)
          |> .getOrElse monster.position
      actAll dice level player (index + 1) (outcome.add { monster | position = destination } 0) waiting

--| What `actAll` leaves of the turn, without the lines it emitted.
def actOutcome (dice: Dice) (level: Level) (player: Position) (index: Nat) (outcome: Outcome) (waiting: List Monster):
    Outcome :=
  (Emit.toList (() => actAll dice level player index outcome waiting)).snd

--| Where a monster would like to go, best first. One that can see the player
--| gives chase, now and then stumbling; one that can't wanders, or stays put.
def monsterChoices (dice: Dice) (index: Nat) (player: Position) (monster: Monster): List Position :=
  let wanders := monster.position.distance player > sightRange ∨ dice.chance (3 * index + 2) 5
  if wanders then
    match dice.upTo (3 * index + 3) 7 with
      | 0 => [monster.position.toward North]
      | 1 => [monster.position.toward South]
      | 2 => [monster.position.toward West]
      | 3 => [monster.position.toward East]
      | _ => []
  else monster.position.closerTo player

--| The neighbouring cells that are closer to `target`, the direction with
--| further to go first.
def Position.closerTo (position target: Position): List Position :=
  let vertical :=
    if target.row < position.row then [position.toward North]
    else if position.row < target.row then [position.toward South]
    else []
  let horizontal :=
    if target.column < position.column then [position.toward West]
    else if position.column < target.column then [position.toward East]
    else []
  if distanceBetween position.row target.row ≥ distanceBetween position.column target.column then vertical ++ horizontal
  else horizontal ++ vertical

--| The first cell that isn't a wall, the player, or another monster's.
def pickFree (level: Level) (choices: List Position) (player: Position) (others: List Monster): Option Position :=
  match choices with
    | [] => None
    | [choice, ..rest] =>
      if isWall level choice ∨ choice == player ∨ (monsterAt choice others).isSome then
        pickFree level rest player others
      else Some choice
