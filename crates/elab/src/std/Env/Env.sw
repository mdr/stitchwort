--| `Env`: the environment variables a program was started with, as an
--| ability. Code that reads one says `{Env}` in its row; `main` puts the
--| real environment on with [`Env.real`], and a test puts on a list,
--| [`Env.fixed`].
--|
--|   import Std (Env, IO)
--|
--|   def port (): {Env} Nat := ((Env.get "PORT").flatMap .toNat).getOr 8080
--|
--|   test "the port can be set" := Env.fixed [("PORT", "9000")] port == 9000
--|
--|   def main(): {IO} () := Env.real (() => IO.print "port ${port ()}")
-- (docs/proposals/host-abilities.md §5.5, stage 1)

--| Reading environment variables.
ability Env where
  get: Text → {Env} Option Text -- the variable's value, or None if it isn't set

--| Runs `prog` on the environment the program was started with. Each part
--| of a value that isn't valid Unicode reads as U+FFFD, the replacement
--| character (how many for one bad run of bytes is the host's choice, so
--| don't count them). Where there is no environment, every variable reads
--| as not set: in a browser, and under [`IO.simulate`].
def Env.real (prog: () → {Env, IO | e} a): {IO | e} a :=
  handle prog() with
    | return result => result
    | Env.get name, resume => resume (IO.host ("env.get", Host.Wire.Words name)).asText

--| The value of `name` in a list of variables and their values: the first,
--| if it is there more than once.
def Env.find (name: Text): (variables: List (Text, Text)) → Option Text
  | [] => None
  | [(key, value), ..rest] => if key == name then Some value else Env.find name rest

--| Runs `prog` on an environment of exactly these variables and values.
def Env.fixed (variables: List (Text, Text)) (prog: () → {Env | e} a): {e} a :=
  handle prog() with
    | return result => result
    | Env.get name, resume => resume (Env.find name variables)

--| The variable's value, or `fallback` if it isn't set.
def Env.getOr (name fallback: Text): {Env} Text := (Env.get name).getOr fallback

--| Under [`Env.fixed`], a variable reads as the list has it.
theorem Env.fixedGet ∀ (variables: List (Text, Text)) (name: Text):
    Env.fixed variables (() => Env.get name) = Env.find name variables :=
  byComputing

--| Under [`Env.fixed`], reading a variable twice gives the same answer:
--| nothing a program does changes its environment.
theorem Env.fixedTwice ∀ (variables: List (Text, Text)) (name: Text):
    Env.fixed variables (() => (Env.get name, Env.get name)) = (Env.find name variables, Env.find name variables) :=
  byComputing

test "Env.fixed: a variable that is set, and one that isn't" :=
  Env.fixed [("HOME", "/home/ada"), ("PORT", "9000")] (() => (Env.get "PORT", Env.get "USER")) == (Some "9000", None)

test "Env.getOr falls back when the variable isn't set" :=
  Env.fixed [("PORT", "9000")] (() => (Env.getOr "PORT" "8080", Env.getOr "HOST" "localhost")) == ("9000", "localhost")

test "Env.real under IO.simulate: nothing is set" :=
  (IO.simulate [] (() => Env.real (() => Env.get "HOME"))).snd == None
