--| What the readers of [`Bytes`] (Bytes/Read.sw) and `span` do with bytes
--| put together from known pieces, and the UTF-8 of texts joined: a proof
--| that something written reads back uses them.
-- A file of its own, so that programs using `Bytes` don't check these
-- proofs.

--| Characters after others are written after them.
theorem Bytes.encodeUtf8Append ∀ (a b: List Char):
    Bytes.encodeUtf8 (a ++ b) = Bytes.encodeUtf8 a ++ Bytes.encodeUtf8 b :=
  match a with
    | [] => byComputing
    | [char, ..rest] =>
      rewrite Bytes.encodeUtf8Append rest b,
          List.appendAssoc (Char.utf8Bytes char) (Bytes.encodeUtf8 rest) (Bytes.encodeUtf8 b)

--| The UTF-8 of two texts joined is their UTF-8 joined.
theorem Bytes.utf8Append ∀ (a b: Text): (a ++ b).utf8 = a.utf8.append b.utf8 :=
  Bytes.toListInjective _ _ (Bytes.encodeUtf8Append a.toList b.toList)

--| The element right after a list's own is at the list's length.
theorem Bytes.getAfterLength ∀ (before after: List a) (x: a): (before ++ [x, ..after]).get before.length = Some x :=
  match before with
    | [] => byComputing
    | [_, ..rest] => Bytes.getAfterLength rest after x

--| Counting on from `before`, the run of bytes that pass ends at the first
--| that doesn't.
theorem Bytes.countWhileRun ∀ (passes: Byte → Bool) (before run after: List Byte) (stop: Byte) (fuel: Nat)
    (all: List.All (byte => passes byte = True) run)
    (stops: passes stop = False)
    (enough: run.length < fuel):
    Bytes.countWhile { toList = before ++ (run ++ [stop, ..after]) } passes before.length fuel
      = before.length + run.length :=
  match run, fuel with
    | [], Succ less => rewrite Bytes.getAfterLength before after stop, stops
    | [byte, ..rest], Succ less =>
      let next := Bytes.countWhileRun passes (before ++ [byte]) rest after stop less all.right stops (arithmetic)
      rewrite Bytes.getAfterLength before (rest ++ [stop, ..after]) byte, all.left then
        (rewrite List.lengthAppend before [byte], List.appendAssoc before [byte] (rest ++ [stop, ..after]) at next then
          Eq.trans next (arithmetic))

--| `span` cuts at the first byte that doesn't pass.
theorem Bytes.spanRun ∀ (passes: Byte → Bool) (run after: Bytes) (stop: Byte)
    (all: List.All (byte => passes byte = True) run.toList)
    (stops: passes stop = False):
    let rest: Bytes := { toList = [stop, ..after.toList] }
    (run.append rest).span passes = (run, rest) :=
  let rest: Bytes := { toList = [stop, ..after.toList] }
  let count :=
    Bytes.countWhileRun passes [] run.toList after.toList stop
      (run.append rest).length
      all
      stops
      (arithmetic [Bytes.lengthAppend run rest, Bytes.lengthEmpty])
  rewrite count, Bytes.takeAppendLength run rest, Bytes.dropAppendLength run rest

--| With one more byte at the front, counting from one place on counts one
--| more.
theorem Bytes.countWhileCons ∀ (passes: Byte → Bool) (first: Byte) (rest: List Byte) (from fuel: Nat):
    Bytes.countWhile { toList = [first, ..rest] } passes (from + 1) fuel
      = Bytes.countWhile { toList = rest } passes from fuel + 1 :=
  match fuel with
    | 0 => byComputing
    | Succ less =>
      match rest.get from with
        | None => byComputing
        | Some byte =>
          match passes byte with
            | True => Bytes.countWhileCons passes first rest (from + 1) less
            | False => byComputing

--| A space before bytes that have no blank at either end is all that
--| `trimBlanks` takes off.
theorem Bytes.trimBlanksSpace ∀ (value: Bytes)
    (trimmed: value.trimBlanks = value):
    (" ".utf8.append value).trimBlanks = value :=
  let led: (" ".utf8.append value).dropWhile Byte.isBlank = value.dropWhile Byte.isBlank :=
    rewrite Bytes.countWhileCons Byte.isBlank (Byte.wrap 32) value.toList 0 value.length
  Eq.trans (Eq.cong (.dropEndWhile Byte.isBlank) led) trimmed

--| Bytes with no blank among them have none to take off.
theorem Bytes.trimBlanksSolid ∀ (bytes: Bytes)
    (solid: List.All (byte => Byte.isBlank byte = False) bytes.toList):
    bytes.trimBlanks = bytes :=
  let front: bytes.dropWhile Byte.isBlank = bytes := match bytes, solid with
    | { toList = [] }, solid => byComputing
    | { toList = [byte, ..rest] }, solid => rewrite solid.left
  let end: Bytes.countEndWhile bytes Byte.isBlank bytes.length = bytes.length := match size: bytes.length with
    | 0 => byComputing
    | Succ before =>
      match found: bytes.get before with
        | None => byComputing
        | Some byte => rewrite List.allMem _ byte _ solid (List.memOfGet bytes.toList before byte found)
  calc bytes.trimBlanks
    _ = bytes.dropEndWhile Byte.isBlank := rewrite front
    _ = bytes := rewrite end, Bytes.takeAll bytes bytes.length (arithmetic)
