import Std (Date, List, Text)

def wordsOf (field: Text): List Text := (field.split ' ').toList.filter (!= "")

-- A wrong step: nothing to rewrite in `day`.
theorem wrong ∀ (title: Text) (date: Date)
    (trimmed: title.trim = title)
    (day: wordsOf ([date.text].joinWith " ") = [date.text]):
    title.trim = title :=
  rewrite trimmed at day then trimmed

-- The same where the date's text is a variable.
theorem wrongToo ∀ (title text: Text)
    (trimmed: title.trim = title)
    (day: wordsOf ([text].joinWith " ") = [text]):
    title.trim = title :=
  rewrite trimmed at day then trimmed
