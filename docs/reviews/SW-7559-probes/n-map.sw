-- The Benchmarks Game's n-body: the sun and the four giant planets, advanced
-- by N steps of 0.01 days with a symplectic integrator. Prints the system's
-- energy before and after, to nine decimals. The argument is N (default
-- 2000000; `-- 1000` for the Game's published -0.169075164 and -0.169087605).
import Std (Array, Fail, Float, IO, Int, Nat, Text)

--| A body: position in astronomical units, velocity in units a year, mass.
type Body = {
  x: Float,
  y: Float,
  z: Float,
  vx: Float,
  vy: Float,
  vz: Float,
  mass: Float
}

def solarMass: Float := 4.0 * 3.141592653589793 * 3.141592653589793

def daysPerYear: Float := 365.24

--| A planet from the Game's table: velocities a day, mass in solar masses.
def planet (x y z vx vy vz mass: Float): Body :=
  { x, y, z, vx = vx * daysPerYear, vy = vy * daysPerYear, vz = vz * daysPerYear, mass = mass * solarMass }

def sun: Body := { x = 0.0, y = 0.0, z = 0.0, vx = 0.0, vy = 0.0, vz = 0.0, mass = solarMass }

def jupiter: Body :=
  planet 4.84143144246472090230e+00
    (-1.16032004402742838994e+00)
    (-1.03622044471123109046e-01)
    1.66007664274403694446e-03
    7.69901118419740425324e-03
    (-6.90460016972063023101e-05)
    9.54791938424326608693e-04

def saturn: Body :=
  planet 8.34336671824457987394e+00 4.12479856412430479406e+00
    (-4.03523417114321381049e-01)
    (-2.76742510726862411077e-03)
    4.99852801234917238300e-03
    2.30417297573763929109e-05
    2.85885980666130812415e-04

def uranus: Body :=
  planet 1.28943695621391309931e+01
    (-1.51111514016986304710e+01)
    (-2.23307578892655734285e-01)
    2.96460137564761618235e-03
    2.37847173959480950905e-03
    (-2.96589568540237561840e-05)
    4.36624404335156298325e-05

def neptune: Body :=
  planet 1.53796971148509165061e+01
    (-2.59193146099879641042e+01)
    1.79258772950371181309e-01
    2.68067772490389322440e-03
    1.62824170038242295273e-03
    (-9.51592254519715870471e-05)
    5.15138902046611451319e-05

--| `bodies` with the first body's velocity set so that the total momentum is
--| zero.
def offsetMomentum (bodies: Array Body): Array Body :=
  let (px, py, pz) :=
    bodies.foldLeft (0.0, 0.0, 0.0) ((px, py, pz) b => (px + b.vx * b.mass, py + b.vy * b.mass, pz + b.vz * b.mass))
  bodies.modify 0 (first => { first | vx = 0.0 - px / solarMass, vy = 0.0 - py / solarMass, vz = 0.0 - pz / solarMass })

--| The velocities of every pair from `(i, j)` on pulled toward each other over
--| `dt`. `body` is body `i` so far, written back once its pairs are done.
def kickFrom (dt: Float) (count i j: Nat) (body: Body) (bodies: Array Body): Array Body
    decreasing (count - i, count - j)
:=
  if j < count then
    let other := bodies.getOr j sun
    let dx := body.x - other.x
    let dy := body.y - other.y
    let dz := body.z - other.z
    let squared := dx * dx + dy * dy + dz * dz
    let magnitude := dt / (squared * Float.sqrt squared)
    let body := { body |
      vx = body.vx - dx * other.mass * magnitude,
      vy = body.vy - dy * other.mass * magnitude,
      vz = body.vz - dz * other.mass * magnitude
    }
    let pushed := { other |
      vx = other.vx + dx * body.mass * magnitude,
      vy = other.vy + dy * body.mass * magnitude,
      vz = other.vz + dz * body.mass * magnitude
    }
    kickFrom dt count i (j + 1) body (bodies.set j pushed)
  else
    let bodies := bodies.set i body
    if i + 1 < count then kickFrom dt count (i + 1) (i + 2) (bodies.getOr (i + 1) sun) bodies else bodies

def Body.drift (body: Body) (dt: Float): Body :=
  { body | x = body.x + dt * body.vx, y = body.y + dt * body.vy, z = body.z + dt * body.vz }

def driftFrom (dt: Float) (bodies: Array Body) (i: Nat): Nat → Array Body
  | Zero => bodies
  | Succ rest => driftFrom dt (bodies.set i ((bodies.getOr i sun).drift dt)) (i + 1) rest

--| `bodies` after `steps` steps of `dt`.
def advance (dt: Float) (bodies: Array Body): Nat → Array Body
  | Zero => bodies
  | Succ steps =>
    let kicked := kickFrom dt bodies.size 0 1 (bodies.getOr 0 sun) bodies
    advance dt (driftFrom dt kicked 0 kicked.size) steps

--| Body `b`'s kinetic energy less the potential energy of its pairs with the
--| bodies after it, from `j` on.
def energyOf (bodies: Array Body) (b: Body) (j: Nat) (energy: Float): Float
    decreasing bodies.size - j
:=
  if j < bodies.size then
    let other := bodies.getOr j sun
    let dx := b.x - other.x
    let dy := b.y - other.y
    let dz := b.z - other.z
    energyOf bodies b (j + 1) (energy - b.mass * other.mass / Float.sqrt (dx * dx + dy * dy + dz * dz))
  else energy

def energy (bodies: Array Body): Float := (0 ..< bodies.size).foldLeft 0.0 (total i =>
  let b := bodies.getOr i sun
  energyOf bodies b (i + 1) (total + 0.5 * b.mass * (b.vx * b.vx + b.vy * b.vy + b.vz * b.vz)))

--| `x` to nine decimals, rounded half up like `%.9f` except for exact ties.
def nineDecimals (x: Float): Text := match Float.toInt (Float.round (x * 1000000000.0)) with
  | None => "nan"
  | Some scaled =>
    let units := scaled.natAbs
    let sign := if scaled < 0 then "-" else ""
    "${sign}${units / 1000000000}.${(Nat.toText (units % 1000000000)).padLeft 9 '0'}"

def main(): {IO, Fail} () :=
  let steps := match IO.args() with
    | [] => 2000000
    | [text] => Fail.need text.toNat "expected no arguments, or a number of steps"
    | _ => Fail.fail "expected no arguments, or a number of steps"
  let start := offsetMomentum [sun, jupiter, saturn, uranus, neptune].toArray
  IO.print (nineDecimals (energy start))
  IO.print (nineDecimals (energy (advance 0.01 start steps)))
