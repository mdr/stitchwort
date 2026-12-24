-- expect-error: E-CANNOT-INFER
-- An update waits for its base's type, and is refused where nothing in the
-- declaration ever says it (SW-7945).

type Book = { pages: List Text, title: Text }

def pageCount (book: Book): Nat :=
  let rename := other => { other | title = "x" }
  book.pages.length
