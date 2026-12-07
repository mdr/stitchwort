# L-INSERT-NEW: A set insertion guarded by a lookup

A hint: `if s.contains k then a else … s.insert k …`, where the `else` arm inserts the same key and uses `s` only there, looks the key up and then inserts it. `match s.insertNew k with | None => a | Some s => …` does one lookup instead of two. `Set.insertNewNone` and `Set.insertNewSome` prove the two equal, so `lint --fix=insert-new` writes the match and its result is worth checking.
