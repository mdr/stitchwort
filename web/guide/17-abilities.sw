-- An ability is a set of operations a function may perform; they appear in
-- its type between braces. Code using them is written in the ordinary
-- direct style.
ability Log where
  say: Text → {Log} ()

def checkout (items: Nat): {Log} Nat :=
  say "checking out ${items} items"
  items * 5

-- A handler decides what the operations mean. Here, they collect the
-- messages in a list instead of printing them. New messages go on the front
-- and the list is turned round once at the end: appending to the end would
-- walk the whole list for every message. (Std.Emit is the ready-made version
-- of this ability and handler.)
def collectLog (prog: () → {Log | e} a): {e} (a, List Text) :=
  let run: List Text → {e} (a, List Text) :=
    handle prog() with
      | return x => acc => (x, acc.reverse)
      | say msg, k => acc => k () [msg, ..acc]
  run []

test "result" := (collectLog (() => checkout 3)).fst == 15
test "messages" := (collectLog (() => checkout 3)).snd == ["checking out 3 items"]
