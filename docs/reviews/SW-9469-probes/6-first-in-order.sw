--| What `.orderBy .id |> .first` gives has the lowest id. No law says what `Sql.Ordered.inOrder` means for a column.
import Std (List, Nat, Sql)

@[sql]
type Waiting = { id: Nat, book: Nat }

type Library = { waiting: List Waiting }

def Waiting.table: Sql.Table Library Waiting := Sql.table .waiting (key := .id)

def queue (book: Nat): Sql.Ordered Library Waiting Waiting := Waiting.table.all |> .whereIs .book book |> .orderBy .id

theorem lowest ∀ (book: Nat) (a b: Waiting) (earlier: (queue book).inOrder a b): a.id ≤ b.id := arithmetic [earlier]
