# E-DOT-NO-RECEIVER: Dot notation on a function that doesn't take the value first

`x.f` passes `x` as `f`'s first argument, and the `f` found here doesn't take one there: it takes another type first, or isn't a function at all. Call it directly with the value in its place, `Meter.add 1 m`, or write it in full.

```sw broken
type Meter = { v: Nat }

@[noReceiver]
def Meter.add (n: Nat) (m: Meter): Meter := { v = n + m.v }

def more (m: Meter): Meter := m.add 1
```

```sw fixed
type Meter = { v: Nat }

@[noReceiver]
def Meter.add (n: Nat) (m: Meter): Meter := { v = n + m.v }

def more (m: Meter): Meter := Meter.add 1 m
```
