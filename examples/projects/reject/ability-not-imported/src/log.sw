namespace Shop.Log

type Entry = { text: Text }

ability Diary where
  note: Text → {Diary} ()
