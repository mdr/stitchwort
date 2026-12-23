-- The Benchmarks Game's n-body: the sun and the four giant planets, advanced
-- by N steps of 0.01 days with a symplectic integrator. Prints the system's
-- energy before and after, to nine decimals. The argument is N.
--
-- Idioms: a `structure` of `Float`s, which holds them unboxed, in an `Array`
-- updated in place while there is one reference to it (reference, "Arrays",
-- lean-lang.org/doc/reference/latest/Basic-Types/Arrays/, and "Floating-Point
-- Numbers"); recursion with `termination_by` for the pairs (reference,
-- "Recursive Definitions").

structure Body where
  x : Float
  y : Float
  z : Float
  vx : Float
  vy : Float
  vz : Float
  mass : Float
deriving Inhabited

def solarMass : Float := 4.0 * 3.141592653589793 * 3.141592653589793

def daysPerYear : Float := 365.24

/-- A planet from the Game's table: velocities a day, mass in solar masses. -/
def planet (x y z vx vy vz mass : Float) : Body :=
  { x, y, z, vx := vx * daysPerYear, vy := vy * daysPerYear, vz := vz * daysPerYear, mass := mass * solarMass }

def sun : Body := { x := 0.0, y := 0.0, z := 0.0, vx := 0.0, vy := 0.0, vz := 0.0, mass := solarMass }

def jupiter : Body := planet 4.84143144246472090230e+00 (-1.16032004402742838994e+00) (-1.03622044471123109046e-01)
  1.66007664274403694446e-03 7.69901118419740425324e-03 (-6.90460016972063023101e-05) 9.54791938424326608693e-04

def saturn : Body := planet 8.34336671824457987394e+00 4.12479856412430479406e+00 (-4.03523417114321381049e-01)
  (-2.76742510726862411077e-03) 4.99852801234917238300e-03 2.30417297573763929109e-05 2.85885980666130812415e-04

def uranus : Body := planet 1.28943695621391309931e+01 (-1.51111514016986304710e+01) (-2.23307578892655734285e-01)
  2.96460137564761618235e-03 2.37847173959480950905e-03 (-2.96589568540237561840e-05) 4.36624404335156298325e-05

def neptune : Body := planet 1.53796971148509165061e+01 (-2.59193146099879641042e+01) 1.79258772950371181309e-01
  2.68067772490389322440e-03 1.62824170038242295273e-03 (-9.51592254519715870471e-05) 5.15138902046611451319e-05

def offsetMomentum (bodies : Array Body) : Array Body :=
  let (px, py, pz) := bodies.foldl (init := (0.0, 0.0, 0.0)) fun (px, py, pz) b =>
    (px + b.vx * b.mass, py + b.vy * b.mass, pz + b.vz * b.mass)
  bodies.modify 0 fun first =>
    { first with vx := 0.0 - px / solarMass, vy := 0.0 - py / solarMass, vz := 0.0 - pz / solarMass }

/-- The velocities of every pair from `(i, j)` on pulled toward each other over
`dt`. `body` is body `i` so far, written back once its pairs are done. -/
def kickFrom (dt : Float) (count i j : Nat) (body : Body) (bodies : Array Body) : Array Body :=
  if j < count then
    let other := bodies[j]!
    let dx := body.x - other.x
    let dy := body.y - other.y
    let dz := body.z - other.z
    let squared := dx * dx + dy * dy + dz * dz
    let magnitude := dt / (squared * Float.sqrt squared)
    let body := { body with
      vx := body.vx - dx * other.mass * magnitude
      vy := body.vy - dy * other.mass * magnitude
      vz := body.vz - dz * other.mass * magnitude }
    let pushed := { other with
      vx := other.vx + dx * body.mass * magnitude
      vy := other.vy + dy * body.mass * magnitude
      vz := other.vz + dz * body.mass * magnitude }
    kickFrom dt count i (j + 1) body (bodies.set! j pushed)
  else
    let bodies := bodies.set! i body
    if i + 1 < count then kickFrom dt count (i + 1) (i + 2) bodies[i + 1]! bodies else bodies
termination_by (count - i, count - j)

def Body.drift (body : Body) (dt : Float) : Body :=
  { body with x := body.x + dt * body.vx, y := body.y + dt * body.vy, z := body.z + dt * body.vz }

def advance (dt : Float) (bodies : Array Body) : Nat → Array Body
  | 0 => bodies
  | steps + 1 =>
    let kicked := kickFrom dt bodies.size 0 1 bodies[0]! bodies
    advance dt (kicked.map (·.drift dt)) steps

/-- Body `b`'s kinetic energy less the potential energy of its pairs with the
bodies after it, from `j` on. -/
def energyOf (bodies : Array Body) (b : Body) (j : Nat) (energy : Float) : Float :=
  if j < bodies.size then
    let other := bodies[j]!
    let dx := b.x - other.x
    let dy := b.y - other.y
    let dz := b.z - other.z
    energyOf bodies b (j + 1) (energy - b.mass * other.mass / Float.sqrt (dx * dx + dy * dy + dz * dz))
  else energy
termination_by bodies.size - j

def energy (bodies : Array Body) : Float :=
  (List.range bodies.size).foldl (fun total i =>
    let b := bodies[i]!
    energyOf bodies b (i + 1) (total + 0.5 * b.mass * (b.vx * b.vx + b.vy * b.vy + b.vz * b.vz))) 0.0

/-- `x` to nine decimals, by scaling and rounding as the Stitchwort port does. -/
def nineDecimals (x : Float) : String :=
  let scaled := (x * 1000000000.0).round
  let units := scaled.abs.toUInt64.toNat
  let sign := if scaled < 0 then "-" else ""
  let fraction := toString (units % 1000000000)
  s!"{sign}{units / 1000000000}.{"".pushn '0' (9 - fraction.length)}{fraction}"

def main (args : List String) : IO Unit := do
  let steps := match args with
    | [text] => text.toNat!
    | _ => 2000000
  let start := offsetMomentum #[sun, jupiter, saturn, uranus, neptune]
  IO.println (nineDecimals (energy start))
  IO.println (nineDecimals (energy (advance 0.01 start steps)))
