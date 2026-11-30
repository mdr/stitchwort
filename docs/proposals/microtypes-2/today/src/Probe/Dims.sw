namespace Probe.Dims

import Std (Int)

-- Full units of measure as a library sketch: the dimension is an index.
type Dim = { length: Int, time: Int }

def Dim.plus (d e: Dim): Dim := { length = d.length + e.length, time = d.time + e.time }

def Dim.minus (d e: Dim): Dim := { length = d.length - e.length, time = d.time - e.time }

def metre: Dim := { length = 1, time = 0 }

def second: Dim := { length = 0, time = 1 }

type Quantity (d: Dim) = { value: Int }

def Quantity.plus [d: Dim] (a b: Quantity d): Quantity d := { value = a.value + b.value }

def Quantity.times [d e: Dim] (a: Quantity d) (b: Quantity e): Quantity (d.plus e) := { value = a.value * b.value }

def Quantity.per [d e: Dim] (a: Quantity d) (b: Quantity e): Quantity (d.minus e) := { value = a.value / b.value }

type Metres = Quantity metre

type Seconds = Quantity second

type Speed = Quantity (metre.minus second)

def distance: Metres := { value = 100 }

def duration: Seconds := { value = 20 }

def speed: Speed := distance.per duration

-- (m/s) * s is m: the checker computes the dimension.
def back: Metres := speed.times duration

test "speed" := speed.value == 5 ∧ back.value == 100

-- Wanted errors.
def e22: Metres := distance.plus duration

def e23: Speed := distance.times duration

-- Generic over the dimension: d + e = e + d is not free.
def swap [d e: Dim] (a: Quantity d) (b: Quantity e): Quantity (d.plus e) := b.times a
