--| Every `step`-th character of a text, as `List.everyNth` does for lists.
-- A file of its own, so that programs using `Text` don't check `List/Stride.sw`
-- and the divisibility lemmas it needs.

--| Every `step`-th character, starting at index `from`: `"abcdefg".everyNth 3 (from := 1)` is
--| `"be"`. As [`List.everyNth`] does for lists (Python's `text[from::step]`), step 0
--| gives just the character at `from`, and an index past the end gives `""`. One
--| pass over the text's characters.
def Text.everyNth (text: Text) (step: Nat) (from: Nat := 0): Text :=
  text.toList.everyNth step (from := from) |> Text.fromList

test "Text.everyNth" :=
  "abcdefg".everyNth 3 == "adg" ∧ "abcdefg".everyNth 3 (from := 1) == "be" ∧ "abcde".everyNth 2 (from := 1) == "bd"
test "Text.everyNth, step 0, past the end, empty" :=
  "abcde".everyNth 0 (from := 2) == "c" ∧ "abc".everyNth 2 (from := 5) == "" ∧ "".everyNth 3 == ""
