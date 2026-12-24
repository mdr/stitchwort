import Std (List, State)

-- A record update whose base has a type not known yet waits for it. Inside a
-- lambda, what `State.get ()` gives has the state's type only once the
-- lambda's row has been compared with the function's, after the call the
-- lambda is passed to (SW-7945).

type Book = { pages: List Text, title: Text }

def addPages (pages: List Text): {State Book} List () := pages.map (page =>
  let book := State.get ()
  State.put { book | pages = book.pages ++ [page] })

test "each page is added" := (State.run { pages = [], title = "t" } (() => addPages ["a", "b"])).fst.pages == ["a", "b"]

-- The same for the fields the constructors of a data type share.
type Shape = | Dot (id: Nat) | Ring (id: Nat) (radius: Nat)

def renumber (ids: List Nat): {State Shape} List () := ids.map (id =>
  let shape := State.get ()
  State.put { shape | id = id })

test "the last number stays" := (State.run (Ring 0 5) (() => renumber [1, 2])).fst == Ring 2 5
