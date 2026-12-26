import Http.Reading (More, Complete, Refused)
import Http.Wire.Framing (Length, Chunked)
import Http.Wire.Chunks (Wait, Whole, Bad)
import Http.Reader.Stage (AtHead, InLength, InChunks, Refusing, Closed)
import Http.Reader.Looked (Waiting, Stopped, Headed)

--| The law of [`Http.Reader`]: its answers are [`Http.read`]'s.
--|
--| [`Http.Reader.readingsAgree`] says it: fed a connection's bytes in any
--| pieces and asked after each, a reader gives the readings that `Http.read`
--| gives of the bytes so far ([`Http.readings`]). `Http.read` starts from
--| the first byte each time; the reader keeps its place, and the rest of
--| this file is why that changes no answer:
--|
--| - a head search resumed from where the last one stopped finds what a
--|   search from the start finds ([`Http.Reader.lookHeadSought`]), and a
--|   head once found stays found ([`Http.Reader.headedAppend`]);
--| - a body by length is counted from the bytes after the head
--|   ([`Http.Reader.lengthAnswers`]);
--| - chunks read on from a pause are the chunks read from the start
--|   ([`Http.Wire.chunksResumed`]), and waiting for a pause's `need` bytes
--|   skips no answer ([`Http.Wire.chunksWaits`]).
--|
--| [`Http.Reader.Tracks`] is what holds of a reader between askings.
-- A file of its own, so that programs using `Http` don't check these
-- proofs.

-- The pieces a body is kept in

--| Pieces of a body (newest first) as [`Http.Wire.keep`] keeps them: each
--| at least twice as long as the one that came after it.
def Http.Wire.Tidy: (pieces: List Bytes) → Prop
  | [] => Unit
  | [piece, ..older] => Http.Wire.After piece older ∧ Http.Wire.Tidy older

--| The newest of `older` is at least twice as long as `piece`.
def Http.Wire.After (piece: Bytes): (older: List Bytes) → Prop
  | [] => Unit
  | [last, .._] => 2 * piece.length ≤ last.length

--| Tidy pieces with one more kept are tidy.
theorem Http.Wire.keepTidy ∀ (piece: Bytes) (pieces: List Bytes)
    (tidy: Http.Wire.Tidy pieces):
    Http.Wire.Tidy (Http.Wire.keep piece pieces) :=
  match pieces with
    | [] => Both byComputing byComputing
    | [last, ..older] =>
      match short: last.length < 2 * piece.length with
        | True => Http.Wire.keepTidy (last.append piece) older tidy.right
        | False => Both (arithmetic) tidy

--| Tidying leaves pieces tidy.
theorem Http.Wire.tidyTidy ∀ (pieces: List Bytes): Http.Wire.Tidy (Http.Wire.tidy pieces) := match pieces with
  | [] => byComputing
  | [piece, ..older] => Http.Wire.keepTidy piece (Http.Wire.tidy older) (Http.Wire.tidyTidy older)

--| Tidy pieces are left as they are.
theorem Http.Wire.tidySame ∀ (pieces: List Bytes) (tidy: Http.Wire.Tidy pieces): Http.Wire.tidy pieces = pieces :=
  match pieces with
    | [] => byComputing
    | [piece] => byComputing
    | [piece, last, ..older] =>
      let long: (last.length < 2 * piece.length) = False :=
        Nat.leqFalseOfLess (2 * piece.length) (Succ last.length) (arithmetic [tidy.left])
      rewrite Http.Wire.tidySame [last, ..older] tidy.right, long

--| Keeping a piece keeps its bytes, after those before it: how the pieces
--| are joined on the way changes nothing in the body.
theorem Http.Wire.keepHolds ∀ (piece: Bytes) (pieces: List Bytes):
    Http.Reader.join Bytes.empty (Http.Wire.keep piece pieces) = Http.Reader.join Bytes.empty [piece, ..pieces] :=
  match pieces with
    | [] => byComputing
    | [last, ..older] =>
      match short: last.length < 2 * piece.length with
        | True =>
          Eq.trans
            (Http.Wire.keepHolds (last.append piece) older)
            (Http.Reader.joinTwo Bytes.empty older last piece).flipped
        | False => byComputing

--| Tidied pieces hold the same body.
theorem Http.Wire.tidyHolds ∀ (pieces: List Bytes):
    Http.Reader.join Bytes.empty (Http.Wire.tidy pieces) = Http.Reader.join Bytes.empty pieces :=
  match pieces with
    | [] => byComputing
    | [piece, ..older] =>
      calc Http.Reader.join Bytes.empty (Http.Wire.tidy [piece, ..older])
        _ = Http.Reader.join Bytes.empty [piece, ..Http.Wire.tidy older] :=
          Http.Wire.keepHolds piece (Http.Wire.tidy older)
        _ = (Http.Reader.join Bytes.empty (Http.Wire.tidy older)).append piece :=
          Http.Reader.joinPiece Bytes.empty (Http.Wire.tidy older) piece
        _ = (Http.Reader.join Bytes.empty older).append piece :=
          Eq.cong (held => Bytes.append held piece) (Http.Wire.tidyHolds older)
        _ = Http.Reader.join Bytes.empty [piece, ..older] := (Http.Reader.joinPiece Bytes.empty older piece).flipped

-- Reading chunks on

--| One step of [`Http.Wire.chunksOnto`] over a whole chunk that isn't the
--| last.
theorem Http.Wire.chunksOntoOn ∀ (left: Nat) (pieces: List Bytes) (bytes: Bytes) (mark size: Nat)
    (found: (bytes.take 10).find 0 Http.Wire.crlf = Some mark)
    (sized: (bytes.take mark).toNatHex (maxDigits := 8) = Some size)
    (within: (left < size) = False)
    (some: (size == 0) = False)
    (enough: size + 2 ≤ (bytes.drop (mark + 2)).length)
    (ended: ((bytes.drop (mark + 2)).drop size).startsWith Http.Wire.crlf = True):
    Http.Wire.chunksOnto left pieces bytes
      = Http.Wire.chunksOnto
        (left - size)
        (Http.Wire.keep ((bytes.drop (mark + 2)).take size) pieces)
        ((bytes.drop (mark + 2)).drop (size + 2)) :=
  let whole: ((bytes.drop (mark + 2)).length < size + 2) = False :=
    Nat.leqFalseOfLess (size + 2) (Succ (bytes.drop (mark + 2)).length) (arithmetic)
  rewrite Http.Wire.chunksOnto.unfold left pieces bytes, found, sized, within, some, whole, ended

--| Reading chunks on from where it paused, with more bytes, is reading
--| the whole from the start: what [`Http.Reader`] relies on to read each
--| chunk once. By induction along [`Http.Wire.chunksOnto`]: a pause hands back
--| the bytes it was given, and a step over a whole chunk is the same step
--| with more bytes after.
theorem Http.Wire.chunksOntoResumed ∀ (left: Nat) (pieces: List Bytes) (bytes more: Bytes) (leftNow: Nat)
    (read: List Bytes) (rest: Bytes) (need: Nat):
    Http.Wire.chunksOnto left pieces bytes = Wait leftNow read rest need
      → Http.Wire.chunksOnto left pieces (bytes.append more) = Http.Wire.chunksOnto leftNow read (rest.append more) :=
  match induct (Http.Wire.chunksOnto left pieces bytes) with
    | eqNoneIfTrue _ _ _ _ _ => waits => cases
    | eqNoneIfFalseIfTrue _ _ _ _ _ _ => waits => cases
    | eqNoneIfFalseIfFalse _ _ _ _ _ _ => waits => cases
    | eqSomeNone _ _ _ _ _ _ => waits => cases
    | eqSomeSomeIfTrue _ _ _ _ _ _ _ _ => waits => cases
    | eqSomeSomeIfFalseIfTrueIfTrue _ _ _ _ _ _ _ _ _ _ => waits => cases
    | eqSomeSomeIfFalseIfTrueIfFalseIfTrue _ _ _ _ _ _ _ _ _ _ _ => waits => cases
    | eqSomeSomeIfFalseIfTrueIfFalseIfFalse _ _ _ _ _ _ _ _ _ _ _ => waits => cases
    | eqSomeSomeIfFalseIfFalseIfTrue _ _ _ _ _ _ _ _ _ _ => waits => cases
    | eqSomeSomeIfFalseIfFalseIfFalseIfFalse _ _ _ _ _ _ _ _ _ _ _ => waits => cases
    | eqSomeSomeIfFalseIfFalseIfFalseIfTrue room earlier input mark found size isSome h1 h2 h3 h4 ih => waits =>
      let after := input.drop (mark + 2)
      let fits := Bytes.findFits (input.take 10) 0 Http.Wire.crlf mark found
      let inside: mark + 2 ≤ input.length := arithmetic [fits.right, Bytes.lengthTakeLe input 10, Http.Wire.crlfLength]
      let afterMore: (input.append more).drop (mark + 2) = after.append more :=
        Bytes.dropAppendWithin input more (mark + 2) inside
      let whole: size + 2 ≤ after.length := arithmetic
      let foundMore: ((input.append more).take 10).find 0 Http.Wire.crlf = Some mark :=
        rewrite Bytes.takeAppend input more 10 then
          Bytes.findAppendFound (input.take 10) (more.take (10 - (input.take 10).length)) 0 Http.Wire.crlf mark found
      let sizedMore: ((input.append more).take mark).toNatHex (maxDigits := 8) = Some size :=
        rewrite Bytes.takeAppendWithin input more mark (arithmetic) then isSome
      let wholeMore: size + 2 ≤ ((input.append more).drop (mark + 2)).length :=
        rewrite afterMore then arithmetic [Bytes.lengthAppend after more]
      let endedMore: (((input.append more).drop (mark + 2)).drop size).startsWith Http.Wire.crlf = True :=
        rewrite afterMore, Bytes.dropAppendWithin after more size (arithmetic) then
          Bytes.startsWithAppendMore (after.drop size) Http.Wire.crlf more h4
      rewrite Http.Wire.chunksOntoOn room earlier
            (input.append more)
            mark
            size
            foundMore
            sizedMore
            h1
            h2
            wholeMore
            endedMore,
          afterMore,
          Bytes.takeAppendWithin after more size (arithmetic),
          Bytes.dropAppendWithin after more (size + 2) whole then
        ih waits

--| Two pauses that are equal agree in each part.
type Http.Wire.SamePause (left leftNow: Nat) (pieces read: List Bytes) (bytes rest: Bytes) (need needNow: Nat): Prop = {
  sameLeft: left = leftNow,
  samePieces: pieces = read,
  sameBytes: bytes = rest,
  sameNeed: need = needNow
}

--| `Wait` is injective.
theorem Http.Wire.waitInjective ∀ (left leftNow: Nat) (pieces read: List Bytes) (bytes rest: Bytes) (need needNow: Nat)
    (same: Wait left pieces bytes need = Wait leftNow read rest needNow):
    Http.Wire.SamePause left leftNow pieces read bytes rest need needNow :=
  {
    sameLeft = Eq.cong
      (match
        | Wait was _ _ _ => was
        | _ => left)
      same,
    samePieces = Eq.cong
      (match
        | Wait _ was _ _ => was
        | _ => pieces)
      same,
    sameBytes = Eq.cong
      (match
        | Wait _ _ was _ => was
        | _ => bytes)
      same,
    sameNeed = Eq.cong
      (match
        | Wait _ _ _ was => was
        | _ => need)
      same
  }

--| A pause's `need` is honest: with more bytes after the pause's, but
--| still fewer than `need` in all, reading on pauses again in the same
--| place. So [`Http.Reader`] needn't look until `need` bytes are there.
--| By induction along [`Http.Wire.chunksOnto`]: a pause for a size line or the
--| last line end asks for one more byte, so nothing was added; a pause
--| inside a chunk finds the same size line and the chunk still short.
theorem Http.Wire.chunksOntoWaits ∀ (left: Nat) (pieces: List Bytes) (bytes more: Bytes) (leftNow: Nat)
    (read: List Bytes) (rest: Bytes) (need: Nat):
    Http.Wire.chunksOnto left pieces bytes = Wait leftNow read rest need
      → (rest.append more).length < need
      → Http.Wire.chunksOnto leftNow read (rest.append more) = Wait leftNow read (rest.append more) need :=
  match induct (Http.Wire.chunksOnto left pieces bytes) with
    | eqNoneIfTrue room earlier input found h1 => waits =>
      short =>
        let same := Http.Wire.waitInjective room leftNow earlier read input rest (input.length + 1) need waits
        let empty: more = Bytes.empty :=
          Bytes.emptyOfLength more
            (arithmetic [
              Bytes.lengthAppend rest more,
              same.sameNeed,
              Eq.cong (held => Bytes.length held) same.sameBytes
            ])
        rewrite empty,
            Bytes.appendEmpty rest,
            <- same.sameLeft,
            <- same.samePieces,
            <- same.sameBytes,
            <- same.sameNeed,
            Http.Wire.chunksOnto.unfold room earlier input,
            found,
            h1
    | eqSomeSomeIfFalseIfTrueIfTrue room earlier input mark found size isSome h1 h2 h3 => waits =>
      short =>
        let same := Http.Wire.waitInjective room leftNow earlier read input rest (input.length + 1) need waits
        let empty: more = Bytes.empty :=
          Bytes.emptyOfLength more
            (arithmetic [
              Bytes.lengthAppend rest more,
              same.sameNeed,
              Eq.cong (held => Bytes.length held) same.sameBytes
            ])
        rewrite empty,
            Bytes.appendEmpty rest,
            <- same.sameLeft,
            <- same.samePieces,
            <- same.sameBytes,
            <- same.sameNeed,
            Http.Wire.chunksOnto.unfold room earlier input,
            found,
            isSome,
            h1,
            h2,
            h3
    | eqSomeSomeIfFalseIfFalseIfTrue room earlier input mark found size isSome h1 h2 h3 => waits =>
      short =>
        let same := Http.Wire.waitInjective room leftNow earlier read input rest (mark + size + 4) need waits
        let fits := Bytes.findFits (input.take 10) 0 Http.Wire.crlf mark found
        let inside: mark + 2 ≤ input.length :=
          arithmetic [fits.right, Bytes.lengthTakeLe input 10, Http.Wire.crlfLength]
        let foundMore: ((input.append more).take 10).find 0 Http.Wire.crlf = Some mark :=
          rewrite Bytes.takeAppend input more 10 then
            Bytes.findAppendFound (input.take 10) (more.take (10 - (input.take 10).length)) 0 Http.Wire.crlf mark found
        let sizedMore: ((input.append more).take mark).toNatHex (maxDigits := 8) = Some size :=
          rewrite Bytes.takeAppendWithin input more mark (arithmetic) then isSome
        let shortMore: ((input.append more).drop (mark + 2)).length < size + 2 :=
          arithmetic [
            Bytes.lengthDrop (input.append more) (mark + 2),
            Bytes.lengthAppend input more,
            Bytes.lengthAppend rest more,
            same.sameNeed,
            Eq.cong (held => Bytes.length held) same.sameBytes
          ]
        rewrite <- same.sameLeft,
            <- same.samePieces,
            <- same.sameBytes,
            <- same.sameNeed,
            Http.Wire.chunksOnto.unfold room earlier (input.append more),
            foundMore,
            sizedMore,
            h1,
            h2,
            shortMore
    | eqSomeSomeIfFalseIfFalseIfFalseIfTrue room earlier input mark found size isSome h1 h2 h3 h4 ih => ih
    | eqNoneIfFalseIfTrue _ _ _ _ _ _ => waits => short => cases
    | eqNoneIfFalseIfFalse _ _ _ _ _ _ => waits => short => cases
    | eqSomeNone _ _ _ _ _ _ => waits => short => cases
    | eqSomeSomeIfTrue _ _ _ _ _ _ _ _ => waits => short => cases
    | eqSomeSomeIfFalseIfTrueIfFalseIfTrue _ _ _ _ _ _ _ _ _ _ _ => waits => short => cases
    | eqSomeSomeIfFalseIfTrueIfFalseIfFalse _ _ _ _ _ _ _ _ _ _ _ => waits => short => cases
    | eqSomeSomeIfFalseIfFalseIfFalseIfFalse room earlier input mark found size isSome h1 h2 h3 h4 => waits =>
      short => cases

--| Where reading pauses after tidy pieces, it hands back tidy pieces. By
--| induction along [`Http.Wire.chunksOnto`]: a pause hands back the pieces
--| it has, and a step keeps one more ([`Http.Wire.keepTidy`]).
theorem Http.Wire.chunksOntoTidy ∀ (left: Nat) (pieces: List Bytes) (bytes: Bytes) (leftNow: Nat) (read: List Bytes)
    (rest: Bytes) (need: Nat):
    Http.Wire.Tidy pieces
      → Http.Wire.chunksOnto left pieces bytes = Wait leftNow read rest need
      → Http.Wire.Tidy read :=
  match induct (Http.Wire.chunksOnto left pieces bytes) with
    | eqNoneIfTrue room earlier input found h1 => tidy =>
      waits =>
        rewrite <- (Http.Wire.waitInjective room leftNow earlier read input rest
              (input.length + 1)
              need
              waits).samePieces then
          tidy
    | eqNoneIfFalseIfTrue _ _ _ _ _ _ => tidy => waits => cases
    | eqNoneIfFalseIfFalse _ _ _ _ _ _ => tidy => waits => cases
    | eqSomeNone _ _ _ _ _ _ => tidy => waits => cases
    | eqSomeSomeIfTrue _ _ _ _ _ _ _ _ => tidy => waits => cases
    | eqSomeSomeIfFalseIfTrueIfTrue room earlier input mark found size isSome h1 h2 h3 => tidy =>
      waits =>
        rewrite <- (Http.Wire.waitInjective room leftNow earlier read input rest
              (input.length + 1)
              need
              waits).samePieces then
          tidy
    | eqSomeSomeIfFalseIfTrueIfFalseIfTrue _ _ _ _ _ _ _ _ _ _ _ => tidy => waits => cases
    | eqSomeSomeIfFalseIfTrueIfFalseIfFalse _ _ _ _ _ _ _ _ _ _ _ => tidy => waits => cases
    | eqSomeSomeIfFalseIfFalseIfTrue room earlier input mark found size isSome h1 h2 h3 => tidy =>
      waits =>
        rewrite <- (Http.Wire.waitInjective room leftNow earlier read input rest
              (mark + size + 4)
              need
              waits).samePieces then
          tidy
    | eqSomeSomeIfFalseIfFalseIfFalseIfFalse _ _ _ _ _ _ _ _ _ _ _ => tidy => waits => cases
    | eqSomeSomeIfFalseIfFalseIfFalseIfTrue room earlier input mark found size isSome h1 h2 h3 h4 ih => tidy =>
      ih (Http.Wire.keepTidy ((input.drop (mark + 2)).take size) earlier tidy)

--| One step of [`Http.Wire.chunks`] over a whole chunk that isn't the
--| last.
theorem Http.Wire.chunksOn ∀ (left: Nat) (pieces: List Bytes) (bytes: Bytes) (mark size: Nat)
    (found: (bytes.take 10).find 0 Http.Wire.crlf = Some mark)
    (sized: (bytes.take mark).toNatHex (maxDigits := 8) = Some size)
    (within: (left < size) = False)
    (some: (size == 0) = False)
    (enough: size + 2 ≤ (bytes.drop (mark + 2)).length)
    (ended: ((bytes.drop (mark + 2)).drop size).startsWith Http.Wire.crlf = True):
    Http.Wire.chunks left pieces bytes
      = Http.Wire.chunks
        (left - size)
        [(bytes.drop (mark + 2)).take size, ..pieces]
        ((bytes.drop (mark + 2)).drop (size + 2)) :=
  Http.Wire.chunksOntoOn left (Http.Wire.tidy pieces) bytes mark size found sized within some enough ended

--| Reading chunks on from where it paused, with more bytes, is reading
--| the whole from the start: what [`Http.Reader`] relies on to read each
--| chunk once. The pieces a pause hands back
--| are tidy, so they are read on from as they are.
theorem Http.Wire.chunksResumed ∀ (left: Nat) (pieces: List Bytes) (bytes more: Bytes) (leftNow: Nat) (read: List Bytes)
    (rest: Bytes) (need: Nat):
    Http.Wire.chunks left pieces bytes = Wait leftNow read rest need
      → Http.Wire.chunks left pieces (bytes.append more) = Http.Wire.chunks leftNow read (rest.append more) :=
  waits =>
    let tidy :=
      Http.Wire.chunksOntoTidy left
        (Http.Wire.tidy pieces)
        bytes
        leftNow
        read
        rest
        need
        (Http.Wire.tidyTidy pieces)
        waits
    Eq.trans
      (Http.Wire.chunksOntoResumed left (Http.Wire.tidy pieces) bytes more leftNow read rest need waits)
      (Eq.cong (kept => Http.Wire.chunksOnto leftNow kept (rest.append more)) (Http.Wire.tidySame read tidy).flipped)

--| A pause's `need` is honest: with more bytes after the pause's, but
--| still fewer than `need` in all, reading on pauses again in the same
--| place. So [`Http.Reader`] needn't look until `need` bytes are there.
theorem Http.Wire.chunksWaits ∀ (left: Nat) (pieces: List Bytes) (bytes more: Bytes) (leftNow: Nat) (read: List Bytes)
    (rest: Bytes) (need: Nat):
    Http.Wire.chunks left pieces bytes = Wait leftNow read rest need
      → (rest.append more).length < need
      → Http.Wire.chunks leftNow read (rest.append more) = Wait leftNow read (rest.append more) need :=
  waits =>
    short =>
      let tidy :=
        Http.Wire.chunksOntoTidy left
          (Http.Wire.tidy pieces)
          bytes
          leftNow
          read
          rest
          need
          (Http.Wire.tidyTidy pieces)
          waits
      Eq.trans
        (Eq.cong (kept => Http.Wire.chunksOnto leftNow kept (rest.append more)) (Http.Wire.tidySame read tidy))
        (Http.Wire.chunksOntoWaits left (Http.Wire.tidy pieces) bytes more leftNow read rest need waits short)

-- The specification, taken apart the way the reader takes it

--| The bytes a request is read from: `bytes` without one empty line at
--| the start, as [`Http.read`] skips it.
def Http.Reader.unled (bytes: Bytes): Bytes := if bytes.startsWith Http.Wire.crlf then bytes.drop 2 else bytes

--| What [`Http.read`] answers for a chunked body read this far, `whole`
--| being all the bytes it was given.
def Http.Reader.chunked (head: Http.Wire.Head) (whole: Bytes) (chunks: Http.Wire.Chunks): (Http.Reading, Bytes) :=
  match chunks with
    | Wait _ _ _ _ => (More, whole)
    | Whole body rest => (Complete { head.request | body } head.close, rest)
    | Bad refusal => (Refused refusal, whole)

--| What [`Http.read`] answers once it has the head, `after` being the
--| bytes after the head and `whole` all the bytes it was given.
def Http.Reader.bodied (limits: Http.Limits) (head: Http.Wire.Head) (whole after: Bytes): (Http.Reading, Bytes) :=
  match head.framing with
    | Length count =>
      if after.length < count then (More, whole)
      else (Complete { head.request | body = after.take count } head.close, after.drop count)
    | Chunked => Http.Reader.chunked head whole (Http.Wire.chunks limits.body [] after)

--| What [`Http.read`] answers for `whole`, given what a look for the head
--| in it found.
def Http.Reader.headed (limits: Http.Limits) (whole: Bytes) (looked: Http.Reader.Looked): (Http.Reading, Bytes) :=
  match looked with
    | Waiting _ => (More, whole)
    | Stopped refusal => (Refused refusal, whole)
    | Headed head after => Http.Reader.bodied limits head whole after

--| [`Http.read`] is a look for the head with nothing remembered, and then
--| the body.
--|
--| Both sides make the same tests in the same order, so the proof splits
--| on each in turn, and last on the reading of the head
--| ([`Http.Wire.head`]) as a whole: neither side looks inside it.
theorem Http.Reader.readIsLooked ∀ (limits: Http.Limits) (bytes: Bytes):
    Http.read bytes (limits := limits) = Http.Reader.headed limits bytes (Http.Reader.lookHead limits None 0 bytes) :=
  let input := Http.Reader.unled bytes
  match line: (input.take (limits.requestLine + 1)).find 0 "\n".utf8 with
    | None => cases
    | Some lineEnd =>
      match ended: (input.take lineEnd).endsWith "\r".utf8 with
        | False => cases
        | True =>
          match blank: (input.take (lineEnd + 1 + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8 with
            | None => cases
            | Some at =>
              match read: Throw.toResult (() =>
                Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice (lineEnd + 1) (at + 2))) with
                | Err refusal => cases
                | Ok head => cases

-- What the reader remembers of a head not yet all there

--| What a reader that hasn't found the request line's end remembers
--| truly: there is no line feed in the first `searched` bytes.
type Http.Reader.LineSought (limits: Http.Limits) (searched: Nat) (bytes: Bytes): Prop = {
  within: searched ≤ (Http.Reader.unled bytes).length,
  inLimit: searched ≤ limits.requestLine + 1,
  missing: ((Http.Reader.unled bytes).take searched).find 0 "\n".utf8 = None,
  settled: 0 < searched → 2 ≤ bytes.length
}

--| What a reader that has found the request line's end, and no blank
--| line yet, remembers truly: where the line ends, and that no blank line
--| lies in the first `searched` bytes.
type Http.Reader.BlankSought (limits: Http.Limits) (lineEnd searched: Nat) (bytes: Bytes): Prop = {
  line: ((Http.Reader.unled bytes).take (limits.requestLine + 1)).find 0 "\n".utf8 = Some lineEnd,
  within: searched ≤ (Http.Reader.unled bytes).length,
  inLimit: searched ≤ lineEnd + 1 + limits.headers,
  missing: ((Http.Reader.unled bytes).take searched).find (lineEnd - 1) "\r\n\r\n".utf8 = None,
  settled: 2 ≤ bytes.length
}

--| What a reader looking for a head remembers truly about `bytes`.
def Http.Reader.Sought (limits: Http.Limits) (line: Option Nat) (searched: Nat) (bytes: Bytes): Prop := match line with
  | None => Http.Reader.LineSought limits searched bytes
  | Some lineEnd => Http.Reader.BlankSought limits lineEnd searched bytes

--| [`Http.Reader.Sought`] of a stage that is looking for a head; no other
--| stage is waited in for one.
def Http.Reader.StageSought (limits: Http.Limits) (stage: Http.Reader.Stage) (bytes: Bytes): Prop := match stage with
  | AtHead line searched => Http.Reader.Sought limits line searched bytes
  | _ => Void

--| Skipping the empty line never adds bytes.
theorem Http.Reader.unledLength ∀ (bytes: Bytes): (Http.Reader.unled bytes).length ≤ bytes.length :=
  match led: bytes.startsWith Http.Wire.crlf with
    | True => arithmetic [Bytes.lengthDrop bytes 2]
    | False => arithmetic

--| A look for the head that has nothing remembered, and says to wait,
--| says to wait in a stage that remembers truly: the searches it made came
--| up empty over all the bytes there were.
theorem Http.Reader.waitingSought ∀ (limits: Http.Limits) (bytes: Bytes) (stage: Http.Reader.Stage)
    (waiting: Http.Reader.lookHead limits None 0 bytes = Waiting stage):
    Http.Reader.StageSought limits stage bytes :=
  let input := Http.Reader.unled bytes
  match lineFound: (input.take (limits.requestLine + 1)).find 0 "\n".utf8 with
    | None =>
      match long: limits.requestLine < input.length with
        | False =>
          match two: 2 ≤ bytes.length with
            | True =>
              let whole: input.take input.length = input.take (limits.requestLine + 1) :=
                Eq.trans
                  (Bytes.takeAll input input.length (arithmetic))
                  (Eq.flipped (Bytes.takeAll input (limits.requestLine + 1) (arithmetic)))
              let staged: AtHead None input.length = stage :=
                Eq.cong
                  (match
                    | Waiting was => was
                    | _ => stage)
                  waiting
              rewrite <- staged then
                {
                  within = arithmetic,
                  inLimit = arithmetic,
                  missing = Eq.trans (Eq.cong (held => Bytes.find held 0 "\n".utf8) whole) lineFound,
                  settled = positive => two
                }
            | False =>
              let staged: AtHead None 0 = stage :=
                Eq.cong
                  (match
                    | Waiting was => was
                    | _ => stage)
                  waiting
              rewrite <- staged then
                { within = arithmetic, inLimit = arithmetic, missing = byComputing, settled = positive => arithmetic }
    | Some lineEnd =>
      match carriage: (input.take lineEnd).endsWith "\r".utf8 with
        | True =>
          match blankFound: (input.take (lineEnd + 1 + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8 with
            | None =>
              match over: lineEnd + 1 + limits.headers ≤ input.length with
                | False =>
                  let whole: input.take input.length = input.take (lineEnd + 1 + limits.headers) :=
                    Eq.trans
                      (Bytes.takeAll input input.length (arithmetic))
                      (Eq.flipped (Bytes.takeAll input (lineEnd + 1 + limits.headers) (arithmetic)))
                  let Both fits same := carriage
                  let lineFits := Bytes.findFits (input.take (limits.requestLine + 1)) 0 "\n".utf8 lineEnd lineFound
                  let staged: AtHead (Some lineEnd) input.length = stage :=
                    Eq.cong
                      (match
                        | Waiting was => was
                        | _ => stage)
                      waiting
                  rewrite <- staged then
                    {
                      line = lineFound,
                      within = arithmetic,
                      inLimit = arithmetic,
                      missing = Eq.trans
                        (Eq.cong (held => Bytes.find held (lineEnd - 1) "\r\n\r\n".utf8) whole)
                        blankFound,
                      settled = arithmetic [
                        Bytes.lengthTake input lineEnd,
                        lineFits.right,
                        Bytes.lengthTakeLe input (limits.requestLine + 1),
                        Http.Reader.unledLength bytes
                      ]
                    }
            | Some blank =>
              match parsed: Throw.toResult (() =>
                Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice (lineEnd + 1) (blank + 2))) with
                | Ok head => cases

--| Once two bytes are there, whether an empty line is skipped is settled:
--| more bytes come after what was left.
theorem Http.Reader.unledAppend ∀ (bytes more: Bytes)
    (settled: 2 ≤ bytes.length):
    Http.Reader.unled (bytes.append more) = (Http.Reader.unled bytes).append more :=
  match led: bytes.startsWith Http.Wire.crlf with
    | True =>
      let stays: (bytes.append more).startsWith Http.Wire.crlf = True :=
        Eq.trans (Bytes.startsWithAppendLong bytes Http.Wire.crlf more (arithmetic [Http.Wire.crlfLength])) led
      rewrite stays then Bytes.dropAppendWithin bytes more 2 settled
    | False =>
      let stays: (bytes.append more).startsWith Http.Wire.crlf = False :=
        Eq.trans (Bytes.startsWithAppendLong bytes Http.Wire.crlf more (arithmetic [Http.Wire.crlfLength])) led
      rewrite stays

--| What a reader looking for a line's end remembers stays true when more
--| bytes arrive.
theorem Http.Reader.lineSoughtAppend ∀ (limits: Http.Limits) (searched: Nat) (bytes more: Bytes)
    (sought: Http.Reader.LineSought limits searched bytes):
    Http.Reader.LineSought limits searched (bytes.append more) :=
  match searched, sought with
    | Zero, sought =>
      { within = arithmetic, inLimit = arithmetic, missing = byComputing, settled = positive => arithmetic }
    | Succ fewer, sought =>
      let two: 2 ≤ bytes.length := sought.settled (arithmetic)
      let grown := Http.Reader.unledAppend bytes more two
      {
        within = arithmetic [
          Eq.cong (held => Bytes.length held) grown,
          Bytes.lengthAppend (Http.Reader.unled bytes) more,
          sought.within
        ],
        inLimit = sought.inLimit,
        missing = rewrite grown, Bytes.takeAppendWithin (Http.Reader.unled bytes) more (Succ fewer) sought.within then
          sought.missing,
        settled = positive => arithmetic [Bytes.lengthAppend bytes more]
      }

--| What a reader looking for the blank line remembers stays true when
--| more bytes arrive.
theorem Http.Reader.blankSoughtAppend ∀ (limits: Http.Limits) (lineEnd searched: Nat) (bytes more: Bytes)
    (sought: Http.Reader.BlankSought limits lineEnd searched bytes):
    Http.Reader.BlankSought limits lineEnd searched (bytes.append more) :=
  let input := Http.Reader.unled bytes
  let grown := Http.Reader.unledAppend bytes more sought.settled
  {
    line = rewrite grown, Bytes.takeAppend input more (limits.requestLine + 1) then
      Bytes.findAppendFound
        (input.take (limits.requestLine + 1))
        (more.take (limits.requestLine + 1 - (input.take (limits.requestLine + 1)).length))
        0
        "\n".utf8
        lineEnd
        sought.line,
    within = arithmetic [Eq.cong (held => Bytes.length held) grown, Bytes.lengthAppend input more, sought.within],
    inLimit = sought.inLimit,
    missing = rewrite grown, Bytes.takeAppendWithin input more searched sought.within then sought.missing,
    settled = arithmetic [Bytes.lengthAppend bytes more, sought.settled]
  }

--| What a reader looking for a head remembers stays true when more bytes
--| arrive.
theorem Http.Reader.soughtAppend ∀ (limits: Http.Limits) (line: Option Nat) (searched: Nat) (bytes more: Bytes)
    (sought: Http.Reader.Sought limits line searched bytes):
    Http.Reader.Sought limits line searched (bytes.append more) :=
  match line, sought with
    | None, sought => Http.Reader.lineSoughtAppend limits searched bytes more sought
    | Some lineEnd, sought => Http.Reader.blankSoughtAppend limits lineEnd searched bytes more sought

--| A look for the head from what the reader remembers finds what a look
--| with nothing remembered finds, while what it remembers is true: the
--| searches it skips had found nothing, and a search resumed three bytes
--| before the new ones misses no blank line.
theorem Http.Reader.lookHeadSought ∀ (limits: Http.Limits) (line: Option Nat) (searched: Nat) (bytes: Bytes)
    (sought: Http.Reader.Sought limits line searched bytes):
    Http.Reader.lookHead limits line searched bytes = Http.Reader.lookHead limits None 0 bytes :=
  let input := Http.Reader.unled bytes
  match line, sought with
    | None, sought =>
      let window := input.take (limits.requestLine + 1)
      let resumed :=
        Bytes.findTakeResumed window searched 0 "\n".utf8
          (arithmetic [Bytes.lengthTake input (limits.requestLine + 1), sought.within, sought.inLimit])
          (rewrite Bytes.takeTake input (limits.requestLine + 1) searched sought.inLimit then sought.missing)
      let place: Nat.max 0 (searched + 1 - "\n".utf8.length) = searched := arithmetic
      let same: window.find 0 "\n".utf8 = window.find searched "\n".utf8 :=
        Eq.trans resumed (Eq.cong (start => Bytes.find window start "\n".utf8) place)
      match lineFound: window.find searched "\n".utf8 with
        | None => rewrite same
        | Some lineEnd =>
          let fits := Bytes.findFits window searched "\n".utf8 lineEnd lineFound
          let later: (lineEnd - 1 < searched - 3) = False :=
            Nat.leqFalseOfLess (searched - 3) (Succ (lineEnd - 1)) (arithmetic [fits.left])
          rewrite same, later then
            match blankFound: (input.take (lineEnd + 1 + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8 with
              | None => byComputing
              | Some blank =>
                match parsed: Throw.toResult (() =>
                  Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice (lineEnd + 1) (blank + 2))) with
                  | Err refusal => byComputing
                  | Ok head => byComputing
    | Some lineEnd, sought =>
      let window := input.take (lineEnd + 1 + limits.headers)
      let resumed :=
        Bytes.findTakeResumed window searched
          (lineEnd - 1)
          "\r\n\r\n".utf8
          (arithmetic [Bytes.lengthTake input (lineEnd + 1 + limits.headers), sought.within, sought.inLimit])
          (rewrite Bytes.takeTake input (lineEnd + 1 + limits.headers) searched sought.inLimit then sought.missing)
      match lower: lineEnd - 1 < searched - 3 with
        | False =>
          rewrite sought.line then
            match blankFound: window.find (lineEnd - 1) "\r\n\r\n".utf8 with
              | None => byComputing
              | Some blank =>
                match parsed: Throw.toResult (() =>
                  Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice (lineEnd + 1) (blank + 2))) with
                  | Err refusal => byComputing
                  | Ok head => byComputing
        | True =>
          let place: Nat.max (lineEnd - 1) (searched + 1 - "\r\n\r\n".utf8.length) = searched - 3 := arithmetic
          let moved: window.find (searched - 3) "\r\n\r\n".utf8 = window.find (lineEnd - 1) "\r\n\r\n".utf8 :=
            Eq.flipped (Eq.trans resumed (Eq.cong (start => Bytes.find window start "\r\n\r\n".utf8) place))
          rewrite sought.line, moved then
            match blankFound: window.find (lineEnd - 1) "\r\n\r\n".utf8 with
              | None => byComputing
              | Some blank =>
                match parsed: Throw.toResult (() =>
                  Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice (lineEnd + 1) (blank + 2))) with
                  | Err refusal => byComputing
                  | Ok head => byComputing

--| What a look with nothing remembered finds when each of its searches
--| succeeds and the head reads: that head, and the bytes after its blank
--| line.
theorem Http.Reader.lookHeadFound ∀ (limits: Http.Limits) (bytes: Bytes) (lineEnd blank: Nat) (head: Http.Wire.Head)
    (lineFound: ((Http.Reader.unled bytes).take (limits.requestLine + 1)).find 0 "\n".utf8 = Some lineEnd)
    (carriage: ((Http.Reader.unled bytes).take lineEnd).endsWith "\r".utf8 = True)
    (blankFound: ((Http.Reader.unled bytes).take (lineEnd + 1 + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8
      = Some blank)
    (parsed: Throw.toResult (() =>
      Http.Wire.head limits
        ((Http.Reader.unled bytes).take (lineEnd - 1))
        ((Http.Reader.unled bytes).slice (lineEnd + 1) (blank + 2)))
      = Ok head):
    Http.Reader.lookHead limits None 0 bytes = Headed head ((Http.Reader.unled bytes).drop (blank + 4)) :=
  rewrite lineFound, carriage, blankFound, parsed

--| [`Http.Reader.headedAppend`] from the searches that found the head and
--| its reading: each search still succeeds with more bytes after, and
--| every piece the head was read from lies within the bytes there were.
theorem Http.Reader.foundAppend ∀ (limits: Http.Limits) (bytes more: Bytes) (lineEnd blank: Nat) (head: Http.Wire.Head)
    (lineFound: ((Http.Reader.unled bytes).take (limits.requestLine + 1)).find 0 "\n".utf8 = Some lineEnd)
    (carriage: ((Http.Reader.unled bytes).take lineEnd).endsWith "\r".utf8 = True)
    (blankFound: ((Http.Reader.unled bytes).take (lineEnd + 1 + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8
      = Some blank)
    (parsed: Throw.toResult (() =>
      Http.Wire.head limits
        ((Http.Reader.unled bytes).take (lineEnd - 1))
        ((Http.Reader.unled bytes).slice (lineEnd + 1) (blank + 2)))
      = Ok head):
    Http.Reader.lookHead limits None 0 (bytes.append more)
      = Headed head (((Http.Reader.unled bytes).drop (blank + 4)).append more) :=
  let input := Http.Reader.unled bytes
  let longer := Http.Reader.unled (bytes.append more)
  let Both fits same := carriage
  let lineFits := Bytes.findFits (input.take (limits.requestLine + 1)) 0 "\n".utf8 lineEnd lineFound
  let blankFits :=
    Bytes.findFits (input.take (lineEnd + 1 + limits.headers)) (lineEnd - 1) "\r\n\r\n".utf8 blank blankFound
  let lineInside: lineEnd + 1 ≤ input.length :=
    arithmetic [lineFits.right, Bytes.lengthTakeLe input (limits.requestLine + 1)]
  let blankInside: blank + 4 ≤ input.length :=
    arithmetic [blankFits.right, Bytes.lengthTakeLe input (lineEnd + 1 + limits.headers)]
  let two: 2 ≤ bytes.length := arithmetic [Bytes.lengthTake input lineEnd, Http.Reader.unledLength bytes]
  let grown: longer = input.append more := Http.Reader.unledAppend bytes more two
  let lineMore: (longer.take (limits.requestLine + 1)).find 0 "\n".utf8 = Some lineEnd :=
    rewrite grown, Bytes.takeAppend input more (limits.requestLine + 1) then
      Bytes.findAppendFound
        (input.take (limits.requestLine + 1))
        (more.take (limits.requestLine + 1 - (input.take (limits.requestLine + 1)).length))
        0
        "\n".utf8
        lineEnd
        lineFound
  let carriageMore: (longer.take lineEnd).endsWith "\r".utf8 = True :=
    rewrite grown, Bytes.takeAppendWithin input more lineEnd (arithmetic) then carriage
  let blankMore: (longer.take (lineEnd + 1 + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8 = Some blank :=
    rewrite grown, Bytes.takeAppend input more (lineEnd + 1 + limits.headers) then
      Bytes.findAppendFound
        (input.take (lineEnd + 1 + limits.headers))
        (more.take (lineEnd + 1 + limits.headers - (input.take (lineEnd + 1 + limits.headers)).length))
        (lineEnd - 1)
        "\r\n\r\n".utf8
        blank
        blankFound
  let lineTaken: longer.take (lineEnd - 1) = input.take (lineEnd - 1) :=
    rewrite grown then Bytes.takeAppendWithin input more (lineEnd - 1) (arithmetic)
  let sliced: longer.slice (lineEnd + 1) (blank + 2) = input.slice (lineEnd + 1) (blank + 2) :=
    rewrite grown then
      Eq.trans
        (Eq.cong
          (dropped => Bytes.take dropped (blank + 2 - (lineEnd + 1)))
          (Bytes.dropAppendWithin input more (lineEnd + 1) lineInside))
        (Bytes.takeAppendWithin
          (input.drop (lineEnd + 1))
          more
          (blank + 2 - (lineEnd + 1))
          (arithmetic [Bytes.lengthDrop input (lineEnd + 1)]))
  let parsedMore: Throw.toResult (() =>
    Http.Wire.head limits (longer.take (lineEnd - 1)) (longer.slice (lineEnd + 1) (blank + 2)))
    = Ok head :=
    calc Throw.toResult
      (() => Http.Wire.head limits (longer.take (lineEnd - 1)) (longer.slice (lineEnd + 1) (blank + 2)))
      _ = Throw.toResult (() =>
          Http.Wire.head limits (input.take (lineEnd - 1)) (longer.slice (lineEnd + 1) (blank + 2))) :=
        Eq.cong
          (line => Throw.toResult (() => Http.Wire.head limits line (longer.slice (lineEnd + 1) (blank + 2))))
          lineTaken
      _ = Throw.toResult (() =>
          Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice (lineEnd + 1) (blank + 2))) :=
        Eq.cong (headers => Throw.toResult (() => Http.Wire.head limits (input.take (lineEnd - 1)) headers)) sliced
      _ = Ok head := parsed
  let afterMore: longer.drop (blank + 4) = (input.drop (blank + 4)).append more :=
    rewrite grown then Bytes.dropAppendWithin input more (blank + 4) blankInside
  Eq.trans
    (Http.Reader.lookHeadFound limits (bytes.append more) lineEnd blank head lineMore carriageMore blankMore parsedMore)
    (Eq.cong (rest => Headed head rest) afterMore)

--| A head that was found is found again, the same, with more bytes after:
--| the bytes after it are the ones there were and then the new ones.
theorem Http.Reader.headedAppend ∀ (limits: Http.Limits) (bytes more: Bytes) (head: Http.Wire.Head) (after: Bytes)
    (headed: Http.Reader.lookHead limits None 0 bytes = Headed head after):
    Http.Reader.lookHead limits None 0 (bytes.append more) = Headed head (after.append more) :=
  let input := Http.Reader.unled bytes
  match lineFound: (input.take (limits.requestLine + 1)).find 0 "\n".utf8 with
    | None =>
      match long: limits.requestLine < input.length with
        | False => cases
    | Some lineEnd =>
      match carriage: (input.take lineEnd).endsWith "\r".utf8 with
        | True =>
          match blankFound: (input.take (lineEnd + 1 + limits.headers)).find (lineEnd - 1) "\r\n\r\n".utf8 with
            | None =>
              match over: lineEnd + 1 + limits.headers ≤ input.length with
                | False => cases
            | Some blank =>
              match parsed: Throw.toResult (() =>
                Http.Wire.head limits (input.take (lineEnd - 1)) (input.slice (lineEnd + 1) (blank + 2))) with
                | Ok found =>
                  let sameHead: found = head :=
                    Eq.cong
                      (match
                        | Headed was _ => was
                        | _ => found)
                      headed
                  let sameAfter: input.drop (blank + 4) = after :=
                    Eq.cong
                      (match
                        | Headed _ was => was
                        | _ => after)
                      headed
                  rewrite <- sameHead, <- sameAfter then
                    Http.Reader.foundAppend limits bytes more lineEnd blank found lineFound carriage blankFound parsed

-- The reader and the specification, side by side

--| What ties a reader's stage and the bytes it holds, `joined`, to
--| [`Http.read`] of `held`, the bytes fed since the last request was
--| given. Looking for a head, the reader holds them all and remembers
--| truly. In a body it holds only the bytes after the head, and reading
--| the body from those answers as `Http.read` does from them all; this is
--| said of the bytes with any more after them, so that it stays true as
--| bytes arrive. A reader that refused or closed tracks nothing.
def Http.Reader.StageTracks (limits: Http.Limits) (stage: Http.Reader.Stage) (joined held: Bytes): Prop :=
  match stage with
    | AtHead line searched => joined = held ∧ Http.Reader.Sought limits line searched held
    | InLength head count =>
      head.framing = Length count
        ∧ (∀ (more: Bytes) => Http.read (held.append more) (limits := limits)
          = Http.Reader.bodied limits head (held.append more) (joined.append more))
    | InChunks head left done =>
      ∀ (more: Bytes) => Http.read (held.append more) (limits := limits)
        = Http.Reader.chunked head (held.append more) (Http.Wire.chunks left done (joined.append more))
    | _ => Void

--| [`Http.Reader.Tracks`], of a reader's parts.
type Http.Reader.Tracked (limits: Http.Limits) (stage: Http.Reader.Stage) (need size: Nat)
    (joined held: Bytes): Prop = {
  sized: size = joined.length,
  patient: ∀ (more: Bytes) => (joined.append more).length < need
    → Http.read (held.append more) (limits := limits) = (More, held.append more),
  staged: Http.Reader.StageTracks limits stage joined held
}

--| The reader is reading the request that `held` holds or begins: `held`
--| is every byte fed since the last request it gave. Its count of bytes
--| is right, it waits for `need` bytes only where [`Http.read`] says
--| `More` until then, and its stage has the bytes' place
--| ([`Http.Reader.StageTracks`]).
def Http.Reader.Tracks (reader: Http.Reader) (held: Bytes): Prop :=
  Http.Reader.Tracked reader.limits reader.stage reader.need reader.size reader.joined held

--| A reader's answer `got`, and the reader it leaves, are what the
--| specification's answer `spec` for `held` calls for: the same reading;
--| after `More` a reader still tracking `held`; after a request the reader
--| for the bytes after it, or a closed one; after a refusal a refusing
--| one.
def Http.Reader.Answers (limits: Http.Limits) (held: Bytes)
    (spec: (Http.Reading, Bytes)) (got: (Http.Reading, Http.Reader)):
    Prop :=
  match spec with
    | (More, _) => got.fst = More ∧ got.snd.limits = limits ∧ Http.Reader.Tracks got.snd held
    | (Complete request close, rest) => got = (Complete request close, Http.Reader.after limits close rest)
    | (Refused refusal, _) => got = (Refused refusal, Http.Reader.holding limits (Refusing refusal) Bytes.empty 0)

--| A reader in a body of known length answers as the specification does.
theorem Http.Reader.lengthAnswers ∀ (limits: Http.Limits) (head: Http.Wire.Head) (count: Nat) (joined held: Bytes)
    (framed: head.framing = Length count)
    (reads: ∀ (more: Bytes) => Http.read (held.append more) (limits := limits)
      = Http.Reader.bodied limits head (held.append more) (joined.append more)):
    Http.Reader.Answers limits held
      (Http.read held (limits := limits))
      (Http.Reader.lookBody limits (InLength head count) joined) :=
  let whole := reads Bytes.empty
  let now: Http.read held (limits := limits) = Http.Reader.bodied limits head held joined :=
    rewrite Bytes.appendEmpty held, Bytes.appendEmpty joined at whole then whole
  match short: joined.length < count with
    | True =>
      rewrite now, framed, short then
        Both byComputing
          (Both byComputing {
            sized = byComputing,
            patient = more => few => Eq.trans (reads more) (rewrite framed, few),
            staged = Both framed reads
          })
    | False => rewrite now, framed, short

--| A reader in a chunked body answers as the specification does: reading
--| on from where the chunks paused is reading them from the start
--| ([`Http.Wire.chunksResumed`]), and it waits only where they would
--| pause again ([`Http.Wire.chunksWaits`]).
theorem Http.Reader.chunksAnswers ∀ (limits: Http.Limits) (head: Http.Wire.Head) (left: Nat)
    (done: List Bytes) (joined held: Bytes)
    (reads: ∀ (more: Bytes) => Http.read (held.append more) (limits := limits)
      = Http.Reader.chunked head (held.append more) (Http.Wire.chunks left done (joined.append more))):
    Http.Reader.Answers limits held
      (Http.read held (limits := limits))
      (Http.Reader.lookBody limits (InChunks head left done) joined) :=
  let whole := reads Bytes.empty
  let now: Http.read held (limits := limits) = Http.Reader.chunked head held (Http.Wire.chunks left done joined) :=
    rewrite Bytes.appendEmpty held, Bytes.appendEmpty joined at whole then whole
  match paused: Http.Wire.chunks left done joined with
    | Wait leftNow read rest need =>
      rewrite now then
        Both byComputing
          (Both byComputing {
            sized = byComputing,
            patient = more =>
              few =>
                Eq.trans
                  (reads more)
                  (rewrite Http.Wire.chunksResumed left done joined more leftNow read rest need paused,
                      Http.Wire.chunksWaits left done joined more leftNow read rest need paused few),
            staged = more =>
              Eq.trans
                (reads more)
                (rewrite Http.Wire.chunksResumed left done joined more leftNow read rest need paused)
          })
    | Whole body rest => rewrite now
    | Bad refusal => rewrite now

--| A reader looking for a head answers as the specification does. What it
--| remembers being true, its look finds what a look with nothing
--| remembered finds ([`Http.Reader.lookHeadSought`]), which is what
--| [`Http.read`] goes by ([`Http.Reader.readIsLooked`]); a head once found
--| stays found as bytes arrive ([`Http.Reader.headedAppend`]), so the
--| body's reader tracks the same bytes.
theorem Http.Reader.headAnswers ∀ (limits: Http.Limits) (line: Option Nat) (searched: Nat) (held: Bytes)
    (sought: Http.Reader.Sought limits line searched held):
    Http.Reader.Answers limits held
      (Http.read held (limits := limits))
      (Http.Reader.look limits (AtHead line searched) held) :=
  let fresh := Http.Reader.lookHeadSought limits line searched held sought
  let spec := Http.Reader.readIsLooked limits held
  match looked: Http.Reader.lookHead limits None 0 held with
    | Waiting stage =>
      rewrite spec, fresh then
        Both byComputing
          (Both byComputing {
            sized = byComputing,
            patient = more => few => Void.impossible (arithmetic),
            staged = match stage, Http.Reader.waitingSought limits held stage looked with
              | AtHead nextLine nextSearched, found => Both byComputing found
          })
    | Stopped refusal => rewrite spec, fresh
    | Headed head after =>
      rewrite fresh then
        match framed: head.framing with
          | Length count => Http.Reader.lengthAnswers limits head count after held framed (more =>
            Eq.trans
              (Http.Reader.readIsLooked limits (held.append more))
              (Eq.cong
                (found => Http.Reader.headed limits (held.append more) found)
                (Http.Reader.headedAppend limits held more head after looked)))
          | Chunked => Http.Reader.chunksAnswers limits head limits.body [] after held (more =>
            calc Http.read (held.append more) (limits := limits)
              _ = Http.Reader.headed limits
                  (held.append more)
                  (Http.Reader.lookHead limits None 0 (held.append more)) :=
                Http.Reader.readIsLooked limits (held.append more)
              _ = Http.Reader.bodied limits head (held.append more) (after.append more) :=
                Eq.cong
                  (found => Http.Reader.headed limits (held.append more) found)
                  (Http.Reader.headedAppend limits held more head after looked)
              _ = Http.Reader.chunked head (held.append more) (Http.Wire.chunks limits.body [] (after.append more)) :=
                rewrite framed)

--| Whatever stage a reader is in, a look at the bytes it holds answers as
--| the specification does for the bytes it tracks.
theorem Http.Reader.lookAnswers ∀ (limits: Http.Limits) (stage: Http.Reader.Stage) (joined held: Bytes)
    (staged: Http.Reader.StageTracks limits stage joined held):
    Http.Reader.Answers limits held (Http.read held (limits := limits)) (Http.Reader.look limits stage joined) :=
  match stage, staged with
    | AtHead line searched, staged =>
      let (Both same sought) := staged
      rewrite same then Http.Reader.headAnswers limits line searched held sought
    | InLength head count, staged =>
      let (Both framed reads) := staged
      Http.Reader.lengthAnswers limits head count joined held framed reads
    | InChunks head left done, staged => Http.Reader.chunksAnswers limits head left done joined held staged
    | Refusing refusal, staged => Void.impossible staged
    | Closed, staged => Void.impossible staged

--| A stage's tie to the specification holds on when a piece arrives: the
--| reader holds the piece too, and `held` has it.
theorem Http.Reader.stageTracksAppend ∀ (limits: Http.Limits) (stage: Http.Reader.Stage) (joined held piece: Bytes)
    (staged: Http.Reader.StageTracks limits stage joined held):
    Http.Reader.StageTracks limits stage (joined.append piece) (held.append piece) :=
  match stage, staged with
    | AtHead line searched, staged =>
      let (Both same sought) := staged
      Both
        (Eq.cong (bytes => Bytes.append bytes piece) same)
        (Http.Reader.soughtAppend limits line searched held piece sought)
    | InLength head count, staged =>
      let (Both framed reads) := staged
      Both framed (more =>
        rewrite Bytes.appendAssoc held piece more, Bytes.appendAssoc joined piece more then reads (piece.append more))
    | InChunks head left done, staged => more =>
      rewrite Bytes.appendAssoc held piece more, Bytes.appendAssoc joined piece more then staged (piece.append more)
    | Refusing refusal, staged => Void.impossible staged
    | Closed, staged => Void.impossible staged

--| A reader's tie to the specification holds on when a piece arrives.
theorem Http.Reader.trackedAppend ∀ (limits: Http.Limits) (stage: Http.Reader.Stage)
    (need size: Nat) (joined held piece: Bytes)
    (tracked: Http.Reader.Tracked limits stage need size joined held):
    Http.Reader.Tracked limits stage need (size + piece.length) (joined.append piece) (held.append piece) :=
  {
    sized = arithmetic [Bytes.lengthAppend joined piece, tracked.sized],
    patient = more =>
      few =>
        rewrite Bytes.appendAssoc held piece more then
          tracked.patient (piece.append more) (rewrite <- Bytes.appendAssoc joined piece more then few),
    staged = Http.Reader.stageTracksAppend limits stage joined held piece tracked.staged
  }

--| Tracking is of the reader's limits, stage, counts and bytes, not of
--| how it keeps the bytes.
theorem Http.Reader.tracksAlike ∀ (a b: Http.Reader) (held: Bytes)
    (alike: Http.Reader.Alike a b)
    (tracks: Http.Reader.Tracks a held):
    Http.Reader.Tracks b held :=
  rewrite <- alike.sameLimits, <- alike.sameStage, <- alike.sameNeed, <- alike.sameSize, <- alike.sameBytes then tracks

--| A reader that isn't refusing or closed, asked, answers as the
--| specification does: it waits without looking only where the
--| specification says `More`, and otherwise looks.
theorem Http.Reader.askedAnswers ∀ (reader: Http.Reader) (held: Bytes)
    (tracks: Http.Reader.Tracks reader held):
    Http.Reader.Answers reader.limits held
      (Http.read held (limits := reader.limits))
      (Http.Reader.answer reader
        (if reader.size < reader.need then None
         else Some (Http.Reader.look reader.limits reader.stage reader.joined))) :=
  match waits: reader.size < reader.need with
    | True =>
      let join := Http.Reader.manyPieces ≤ reader.count
      let alike := Http.Reader.tidiedAlike join reader
      let few: (reader.joined.append Bytes.empty).length < reader.need :=
        rewrite Bytes.appendEmpty reader.joined then arithmetic [tracks.sized]
      let quiet := tracks.patient Bytes.empty few
      let now: Http.read held (limits := reader.limits) = (More, held) :=
        rewrite Bytes.appendEmpty held at quiet then quiet
      rewrite now then
        Both byComputing
          (Both
            (Eq.flipped alike.sameLimits)
            (Http.Reader.tracksAlike reader (Http.Reader.tidied reader join) held alike tracks))
    | False => Http.Reader.lookAnswers reader.limits reader.stage reader.joined held tracks.staged

--| Fed a piece and asked, a reader answers as the specification does for
--| the bytes it tracked and then the piece.
theorem Http.Reader.fedAnswers ∀ (reader: Http.Reader) (piece held: Bytes)
    (tracks: Http.Reader.Tracks reader held):
    Http.Reader.Answers reader.limits
      (held.append piece)
      (Http.read (held.append piece) (limits := reader.limits))
      (reader.feed piece).next :=
  match reader, tracks with
    | { limits, stage, unread, pieces, count, size, need }, tracks =>
      let fed: Http.Reader.Tracked limits stage need
        (size + piece.length)
        (Http.Reader.join unread [piece, ..pieces])
        (held.append piece) :=
        rewrite Http.Reader.joinPiece unread pieces piece then
          Http.Reader.trackedAppend limits stage need size (Http.Reader.join unread pieces) held piece tracks
      match stage, fed with
        | AtHead line searched, fed =>
          Http.Reader.askedAnswers
            {
              limits,
              stage = AtHead line searched,
              unread,
              pieces = [piece, ..pieces],
              count = count + 1,
              size = size + piece.length,
              need
            }
            (held.append piece)
            fed
        | InLength head length, fed =>
          Http.Reader.askedAnswers
            {
              limits,
              stage = InLength head length,
              unread,
              pieces = [piece, ..pieces],
              count = count + 1,
              size = size + piece.length,
              need
            }
            (held.append piece)
            fed
        | InChunks head left done, fed =>
          Http.Reader.askedAnswers
            {
              limits,
              stage = InChunks head left done,
              unread,
              pieces = [piece, ..pieces],
              count = count + 1,
              size = size + piece.length,
              need
            }
            (held.append piece)
            fed
        | Refusing refusal, fed => Void.impossible fed.staged
        | Closed, fed => Void.impossible fed.staged

-- The law

--| The specification of a connection read piece by piece: what
--| [`Http.read`] says of the bytes so far, after each piece arrives.
--| `held` is the bytes that arrived before `pieces` and belong to no
--| request given yet.
--|
--| Each reading is `Http.read`'s of all the bytes since the last request
--| given. After a request, reading goes on from the bytes `Http.read`
--| left: a second request already whole in them is given when the next
--| piece arrives (an empty piece will do), since a reading is given per
--| piece. After a refusal every reading is that refusal, and after a
--| request that asked to close every reading is `More`: nothing more is
--| read.
def Http.readings (limits: Http.Limits) (held: Bytes): (pieces: List Bytes) → List Http.Reading
  | [] => []
  | [piece, ..later] =>
    match Http.read (held.append piece) (limits := limits) with
      | (More, _) => [More, ..Http.readings limits (held.append piece) later]
      | (Complete request close, rest) =>
        [Complete request close, ..(if close then later.map (_ => More) else Http.readings limits rest later)]
      | (Refused refusal, _) => [Refused refusal, ..later.map (_ => Refused refusal)]

--| What the reader answers when it is fed each of `pieces` and asked
--| after each.
def Http.Reader.readings (reader: Http.Reader): (pieces: List Bytes) → List Http.Reading
  | [] => []
  | [piece, ..later] =>
    let asked := (reader.feed piece).next
    [asked.fst, ..Http.Reader.readings asked.snd later]

--| A reader that refused answers that refusal whatever it is fed.
theorem Http.Reader.refusingReadings ∀ (limits: Http.Limits) (refusal: Http.Refusal) (pieces: List Bytes):
    (Http.Reader.holding limits (Refusing refusal) Bytes.empty 0).readings pieces = pieces.map (_ => Refused refusal) :=
  match pieces with
    | [] => byComputing
    | [piece, ..later] => Eq.cong (Cons (Refused refusal)) (Http.Reader.refusingReadings limits refusal later)

--| A closed reader answers `More` whatever it is fed.
theorem Http.Reader.closedReadings ∀ (limits: Http.Limits) (pieces: List Bytes):
    (Http.Reader.holding limits Closed Bytes.empty 0).readings pieces = pieces.map (_ => More) :=
  match pieces with
    | [] => byComputing
    | [piece, ..later] => Eq.cong (Cons More) (Http.Reader.closedReadings limits later)

--| A reader holding `rest` and nothing else, at the start of a request,
--| tracks `rest`.
theorem Http.Reader.startTracks ∀ (limits: Http.Limits) (rest: Bytes):
    Http.Reader.Tracks (Http.Reader.holding limits (AtHead None 0) rest 0) rest :=
  {
    sized = byComputing,
    patient = more => few => Void.impossible (arithmetic),
    staged = Both byComputing {
      within = arithmetic,
      inLimit = arithmetic,
      missing = byComputing,
      settled = positive => Void.impossible (arithmetic)
    }
  }

--| A reader tracking `held` gives, piece by piece, the specification's
--| readings from `held` on. By induction on the pieces: fed a piece and
--| asked, it answers as the specification does
--| ([`Http.Reader.fedAnswers`]), and the reader it leaves tracks the same
--| bytes after `More`, tracks the bytes after the request after a
--| request, and is closed or refusing where the specification stops.
theorem Http.Reader.tracksReadings ∀ (reader: Http.Reader) (held: Bytes) (pieces: List Bytes)
    (tracks: Http.Reader.Tracks reader held):
    reader.readings pieces = Http.readings reader.limits held pieces :=
  match pieces with
    | [] => byComputing
    | [piece, ..later] =>
      let answers := Http.Reader.fedAnswers reader piece held tracks
      match spec: Http.read (held.append piece) (limits := reader.limits) with
        | (More, rest) =>
          let (Both more (Both sameLimits next)) := answers
          Eq.trans
            (Eq.cong (first => [first, ..Http.Reader.readings (reader.feed piece).next.snd later]) more)
            (Eq.cong
              (Cons More)
              (Eq.trans
                (Http.Reader.tracksReadings (reader.feed piece).next.snd (held.append piece) later next)
                (Eq.cong (limits => Http.readings limits (held.append piece) later) sameLimits)))
        | (Complete request close, rest) =>
          rewrite answers then
            match close with
              | True => Eq.cong (Cons (Complete request True)) (Http.Reader.closedReadings reader.limits later)
              | False =>
                Eq.cong
                  (Cons (Complete request False))
                  (Http.Reader.tracksReadings
                    (Http.Reader.holding reader.limits (AtHead None 0) rest 0)
                    rest
                    later
                    (Http.Reader.startTracks reader.limits rest))
        | (Refused refusal, rest) =>
          rewrite answers then
            Eq.cong (Cons (Refused refusal)) (Http.Reader.refusingReadings reader.limits refusal later)

--| The reader's answers are [`Http.read`]'s. However a connection's bytes
--| are cut into pieces, a reader fed each piece and asked after each gives
--| the readings that `Http.read` gives of the bytes so far
--| ([`Http.readings`]): the same requests and refusals, each at the piece
--| where `Http.read` first has it, and `More` until then.
theorem Http.Reader.readingsAgree ∀ (limits: Http.Limits) (pieces: List Bytes):
    (Http.Reader.start (limits := limits)).readings pieces = Http.readings limits Bytes.empty pieces :=
  Http.Reader.tracksReadings
    (Http.Reader.start (limits := limits))
    Bytes.empty
    pieces
    (Http.Reader.startTracks limits Bytes.empty)

-- Examples: the lemmas whose conditions a search doesn't meet by chance do apply

--| The head of `GET / HTTP/1.1` sent to host `a`.
def Http.ReaderLaw.Tests.head: Http.Wire.Head := {
  request = {
    method = Http.Method.Get,
    path = [],
    query = [],
    headers = { entries = [Http.Header.of "host" "a"] },
    body = Bytes.empty
  },
  close = False,
  expects = False,
  framing = Length 0
}

theorem Http.Wire.chunksOnExample: Http.Wire.chunks 10 [] "3\r\nabc\r\n0\r\n\r\n".utf8
      = Http.Wire.chunks 7 ["abc".utf8] "0\r\n\r\n".utf8 :=
  Http.Wire.chunksOn 10 [] "3\r\nabc\r\n0\r\n\r\n".utf8 1 3 byComputing byComputing byComputing byComputing byComputing
      byComputing

theorem Http.Reader.lookHeadFoundExample: Http.Reader.lookHead Http.Limits.default None 0
        "GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8
      = Headed Http.ReaderLaw.Tests.head Bytes.empty :=
  Http.Reader.lookHeadFound Http.Limits.default "GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8 15 23 Http.ReaderLaw.Tests.head
      byComputing byComputing byComputing byComputing

theorem Http.Reader.foundAppendExample: Http.Reader.lookHead Http.Limits.default None 0
      ("GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8.append "ab".utf8)
      = Headed Http.ReaderLaw.Tests.head "ab".utf8 :=
  Http.Reader.foundAppend Http.Limits.default "GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8 "ab".utf8 15 23
      Http.ReaderLaw.Tests.head byComputing byComputing byComputing byComputing

theorem Http.Reader.headedAppendExample: Http.Reader.lookHead Http.Limits.default None 0
      ("GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8.append "ab".utf8)
      = Headed Http.ReaderLaw.Tests.head "ab".utf8 :=
  Http.Reader.headedAppend Http.Limits.default "GET / HTTP/1.1\r\nHost: a\r\n\r\n".utf8 "ab".utf8
      Http.ReaderLaw.Tests.head Bytes.empty Http.Reader.lookHeadFoundExample

-- Tests

--| The specification's readings of `pieces`, as text.
def Http.ReaderLaw.Tests.spec (pieces: List Text): List Text :=
  Http.readings Http.Limits.default Bytes.empty (pieces.map .utf8) |> .map Http.Tests.shown

--| The reader's readings of `pieces`, as text.
def Http.ReaderLaw.Tests.reader (pieces: List Text): List Text :=
  Http.Reader.start.readings (pieces.map .utf8) |> .map Http.Tests.shown

test "Http.readings: a request is given at the piece that completes it, and one already whole behind it at the next" :=
  let pieces := ["GET /a HTTP/1.1\r\nHo", "st: a\r\n\r\nGET /b HTTP/1.1\r\nHost: a\r\n\r\n", "", ""]
  Http.ReaderLaw.Tests.spec pieces == ["more", "GET [a] ? [host=a] ", "GET [b] ? [host=a] ", "more"]
    && Http.ReaderLaw.Tests.reader pieces == Http.ReaderLaw.Tests.spec pieces
test "Http.readings: after a refusal every reading is the refusal, and after a close every reading is more" :=
  let refused := ["GET /a HTTP/1.1\n", "GET /b HTTP/1.1\r\nHost: a\r\n\r\n", ""]
  let closed := ["GET /a HTTP/1.1\r\nHost: a\r\nConnection: close\r\n\r\n", "GET /b HTTP/1.1\r\nHost: a\r\n\r\n", ""]
  Http.ReaderLaw.Tests.spec refused == ["refused 400", "refused 400", "refused 400"]
    && Http.ReaderLaw.Tests.reader refused == Http.ReaderLaw.Tests.spec refused
    && Http.ReaderLaw.Tests.spec closed == ["GET [a] ? [host=a;connection=close]  close", "more", "more"]
    && Http.ReaderLaw.Tests.reader closed == Http.ReaderLaw.Tests.spec closed
