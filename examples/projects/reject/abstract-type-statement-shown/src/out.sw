-- Each definition would get a `Pass` the home never made, or a field it never gave
-- out, worked out by the checker from a statement of the home's that shows it.
namespace Out
import Home (Pass, Tally, Holds, Tagged, Mark, Ticket)
import Std (Nat, List)

def grab [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass

def grabWritten (pass: Pass) (same: Pass.use pass 0 = Pass.use pass 0): Pass := pass

def grabMade [pass: Pass] (same: Pass.make = pass): Pass := pass

def grabList [passes: List Pass] (same: [Pass.make] = passes): List Pass := passes

def tag [pass: Pass] (same: Pass.use pass 0 = Pass.use pass 0): Tagged pass := { n = 0 }

def nOf [pass: Pass] (tagged: Tagged pass): Nat := tagged.n

def held [pass: Pass] (holds: Holds pass): Pass := pass

def peek [n: Nat] (tally: Tally) (same: tally.yeses = n): Nat := n

def keep [found: Tally] (same: Tally.empty = found): Tally := found

-- 1. an implicit argument
def viaImplicit: Pass := grab Pass.shown

-- 2. a `_`
def viaHole: Pass := grabWritten _ Pass.shown

-- 3. a lemma that says what the home's function gives
def viaLemma: Pass := grabMade Pass.makeIs

-- 4. through a `let`
def viaLet: Pass :=
  let same := Pass.makeIs
  grabMade same

-- 5. a constructor of an ordinary type of the home's
def viaConstructor: Pass := held Held

-- 6. a pipe and a section
def viaPipe: Pass := Pass.shown |> grab

def viaSection: Pass := (grabWritten _) Pass.shown

-- 7. inside a list
def viaList: List Pass := grabList Pass.listed

-- 8. inside a pair
def viaPair: (Pass, Nat) := (grab Pass.shown, 1)

-- 9. in a test
test "a pass in a test" := match Begin (grab Pass.shown) with
  | Begin _ => True
  | End _ => False

-- 10. as the index of a type
def viaIndex: Nat := (tag Pass.shown).n

def viaValue: Nat := nOf Home.aTag

-- a record
def viaRecord: Tally := keep Tally.emptyIs

-- a field read
def viaRead (tally: Tally): Nat := peek tally (Tally.yesesIs tally)

-- a synonym is what it stands for
def viaSynonym (mine: Home.Mine): Pass := held mine

-- An ordinary record of the home's whose fields' types show the pass: its fields
-- are hidden however they are read or given.
def viaDot (ticket: Ticket): Pass := held ticket.holds

def viaPattern (ticket: Ticket): Pass := match ticket with | { holds, seat } => held holds

def viaLetPattern (ticket: Ticket): Pass :=
  let { holds, .. } := ticket
  held holds

def viaUpdate (ticket: Ticket): Ticket := { ticket | holds = ticket.holds }

def viaLiteral (holding: (pass: Pass) → Holds pass): Ticket := { seat = 1, holds = holding _ }
