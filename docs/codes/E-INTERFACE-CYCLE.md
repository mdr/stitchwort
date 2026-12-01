# E-INTERFACE-CYCLE: Superclasses that form a cycle

A field whose type is an interface is a superclass, and superclasses can't form a cycle: `Ping` can't contain a `Pong` that contains a `Ping`. Break the cycle by removing a field, or by moving what both need out of the cycle.

```sw broken
interface Ping (a: Type) =
  { pong: Pong a, ping: a → Text }

interface Pong (a: Type) =
  { ping: Ping a, pong: a → Text }
```

```sw fixed
interface Ping (a: Type) =
  { ping: a → Text }

interface Pong (a: Type) =
  { ping: Ping a, pong: a → Text }
```
