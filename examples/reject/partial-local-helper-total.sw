-- expect-error: E-PARTIAL
-- A handler whose callback is called from a local helper takes a program that
-- might not finish (SW-7863), and is then partial itself, so a definition
-- whose type doesn't say `Partial` can't run it, and nor can a theorem: here
-- `answer` would be a value of a type with none, and so a proof of anything.
ability Ask where
  ask: () → {Ask} Nat

def Ask.telling (say: Nat → {e} ()) (prog: () → {Ask | e} a): {e} a :=
  let told := (count: Nat) =>
    say count
    count
  let run: Nat → {e} a :=
    handle prog() with
      | return result => _ => result
      | Ask.ask _, resume => count => resume (told count) (count + 1)
  run 0

type Never: Type

def forever (n: Nat): {Ask, Partial} Never := forever (n + Ask.ask ())

def answer: Never := Ask.telling (_ => ()) (() => forever 0)

theorem contradiction: Void := noNever answer

theorem straight: Void := noNever (Ask.telling (_ => ()) (() => forever 0))

def noNever: Never → Void
  | ()
