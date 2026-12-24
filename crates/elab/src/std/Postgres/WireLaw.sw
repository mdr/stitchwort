import Postgres.Cut (Short, Whole, Broken)
import Postgres.Broken (UnknownType, BadLength)
import Postgres.Reading (More, Message, Refused)

--| The laws of [`Postgres.Wire.cut`] and [`Postgres.Reader`]: how a
--| connection's bytes are cut into pieces makes no difference to the
--| messages read from them, and a message written is the message read.
--|
--| - [`Postgres.Wire.cutAppend`]: a whole message, or nonsense, is the
--|   same with more bytes after it; and [`Postgres.readAppend`], the same
--|   of a decoded message. So asking early or late gives one answer.
--| - [`Postgres.Wire.cutWaits`]: a cut that waits for `need` bytes waits
--|   until they have come, so a reader that doesn't look meanwhile
--|   misses nothing.
--| - [`Postgres.Reader.nextAgrees`], with
--|   [`Postgres.Reader.startTracks`] and [`Postgres.Reader.feedTracks`]:
--|   a reader fed any pieces answers as [`Postgres.read`] does of the
--|   bytes joined.
--| - [`Postgres.Wire.cutFramed`]: a message as
--|   [`Postgres.Wire.framed`] writes it is cut back off as its type and
--|   body, with [`Postgres.Wire.toNumberInt32`] for its length.
--|
--| The first six theorems say what [`Postgres.Wire.cut`] answers in each
--| of its six cases, from the tests it makes in order; the proofs after
--| them split on those tests and use these.

--| Whether the cut is of bytes that don't yet hold a whole message.
def Postgres.Cut.isWaiting: Postgres.Cut → Bool := matches | Short _

--| A cut with `more` bytes after what was left.
def Postgres.Cut.withMore (cut: Postgres.Cut) (more: Bytes): Postgres.Cut := match cut with
  | Whole tag body rest => Whole tag body (rest.append more)
  | other => other

--| No bytes: wait for the type byte.
theorem Postgres.Wire.cutEmpty ∀ (limits: Postgres.Limits) (bytes: Bytes)
    (none: (bytes.length < 1) = True):
    Postgres.Wire.cut limits bytes = Short 1 :=
  rewrite none

--| A type byte this client doesn't know: nonsense, at once.
theorem Postgres.Wire.cutUnknown ∀ (limits: Postgres.Limits) (bytes: Bytes)
    (some: (bytes.length < 1) = False)
    (unknown: Postgres.Wire.isKnown (Postgres.Wire.toNumber (bytes.take 1)) = False):
    Postgres.Wire.cut limits bytes = Broken (UnknownType (Postgres.Wire.toNumber (bytes.take 1))) :=
  rewrite some, unknown

--| A known type and fewer than five bytes: wait for the length.
theorem Postgres.Wire.cutHeadless ∀ (limits: Postgres.Limits) (bytes: Bytes)
    (some: (bytes.length < 1) = False)
    (known: Postgres.Wire.isKnown (Postgres.Wire.toNumber (bytes.take 1)) = True)
    (headless: (bytes.length < 5) = True):
    Postgres.Wire.cut limits bytes = Short 5 :=
  rewrite some, known, headless

--| A length under four or over the type's limit: nonsense, before any
--| of the body is waited for.
theorem Postgres.Wire.cutBadLength ∀ (limits: Postgres.Limits) (bytes: Bytes)
    (some: (bytes.length < 1) = False)
    (known: Postgres.Wire.isKnown (Postgres.Wire.toNumber (bytes.take 1)) = True)
    (headed: (bytes.length < 5) = False)
    (bad: (Postgres.Wire.toNumber (bytes.slice 1 5) < 4
      ∨ limits.of (Postgres.Wire.toNumber (bytes.take 1)) < Postgres.Wire.toNumber (bytes.slice 1 5))
      = True):
    Postgres.Wire.cut limits bytes
      = Broken (BadLength (Postgres.Wire.toNumber (bytes.take 1)) (Postgres.Wire.toNumber (bytes.slice 1 5))) :=
  rewrite some, known, headed, bad

--| A good length and fewer bytes than it counts: wait for them all.
theorem Postgres.Wire.cutShort ∀ (limits: Postgres.Limits) (bytes: Bytes)
    (some: (bytes.length < 1) = False)
    (known: Postgres.Wire.isKnown (Postgres.Wire.toNumber (bytes.take 1)) = True)
    (headed: (bytes.length < 5) = False)
    (sized: (Postgres.Wire.toNumber (bytes.slice 1 5) < 4
      ∨ limits.of (Postgres.Wire.toNumber (bytes.take 1)) < Postgres.Wire.toNumber (bytes.slice 1 5))
      = False)
    (short: (bytes.length < Postgres.Wire.toNumber (bytes.slice 1 5) + 1) = True):
    Postgres.Wire.cut limits bytes = Short (Postgres.Wire.toNumber (bytes.slice 1 5) + 1) :=
  rewrite some, known, headed, sized, short

--| A good length and all its bytes: the message, and what follows it.
theorem Postgres.Wire.cutWhole ∀ (limits: Postgres.Limits) (bytes: Bytes)
    (some: (bytes.length < 1) = False)
    (known: Postgres.Wire.isKnown (Postgres.Wire.toNumber (bytes.take 1)) = True)
    (headed: (bytes.length < 5) = False)
    (sized: (Postgres.Wire.toNumber (bytes.slice 1 5) < 4
      ∨ limits.of (Postgres.Wire.toNumber (bytes.take 1)) < Postgres.Wire.toNumber (bytes.slice 1 5))
      = False)
    (arrived: (bytes.length < Postgres.Wire.toNumber (bytes.slice 1 5) + 1) = False):
    Postgres.Wire.cut limits bytes
      = Whole
        (Postgres.Wire.toNumber (bytes.take 1))
        (bytes.slice 5 (Postgres.Wire.toNumber (bytes.slice 1 5) + 1))
        (bytes.drop (Postgres.Wire.toNumber (bytes.slice 1 5) + 1)) :=
  rewrite some, known, headed, sized, arrived

--| Bytes that reach a count reach it still with more after them.
theorem Postgres.Wire.reachedAppend ∀ (bytes more: Bytes) (count: Nat)
    (reached: (bytes.length < count) = False):
    ((bytes.append more).length < count) = False :=
  Nat.leqFalseOfLess count (Succ (bytes.append more).length) (arithmetic [Bytes.lengthAppend bytes more])

--| A message's type byte is the same with more bytes after it.
theorem Postgres.Wire.tagAppend ∀ (bytes more: Bytes)
    (some: (bytes.length < 1) = False):
    (bytes.append more).take 1 = bytes.take 1 :=
  Bytes.takeAppendWithin bytes more 1 (arithmetic)

--| A message's length field is the same with more bytes after it.
theorem Postgres.Wire.headAppend ∀ (bytes more: Bytes)
    (headed: (bytes.length < 5) = False):
    (bytes.append more).slice 1 5 = bytes.slice 1 5 :=
  rewrite Bytes.dropAppendWithin bytes more 1 (arithmetic) then
    Bytes.takeAppendWithin (bytes.drop 1) more 4 (arithmetic [Bytes.lengthDrop bytes 1])

--| A message's body is the same with more bytes after it.
theorem Postgres.Wire.bodyAppend ∀ (bytes more: Bytes) (to: Nat)
    (headed: (bytes.length < 5) = False)
    (arrived: (bytes.length < to) = False):
    (bytes.append more).slice 5 to = bytes.slice 5 to :=
  rewrite Bytes.dropAppendWithin bytes more 5 (arithmetic) then
    Bytes.takeAppendWithin (bytes.drop 5) more (to - 5) (arithmetic [Bytes.lengthDrop bytes 5])

--| A cut that isn't waiting is not changed by what arrives later: a whole
--| message is the same message, with the new bytes after what it left,
--| and nonsense is the same nonsense. So it makes no difference to a
--| message whether it is read as soon as it is whole or after more has
--| come.
--|
--| Both sides make the same tests in the same order, and each test looks
--| only at bytes that were already there: the type byte, the length, the
--| body.
theorem Postgres.Wire.cutAppend ∀ (limits: Postgres.Limits) (bytes more: Bytes)
    (settled: (Postgres.Wire.cut limits bytes).isWaiting = False):
    Postgres.Wire.cut limits (bytes.append more) = (Postgres.Wire.cut limits bytes).withMore more :=
  match none: bytes.length < 1 with
    | False =>
      let tag := Postgres.Wire.tagAppend bytes more none
      let some := Postgres.Wire.reachedAppend bytes more 1 none
      match known: Postgres.Wire.isKnown (Postgres.Wire.toNumber (bytes.take 1)) with
        | False =>
          let unknown: Postgres.Wire.isKnown (Postgres.Wire.toNumber ((bytes.append more).take 1)) = False :=
            rewrite tag then known
          rewrite Postgres.Wire.cutUnknown limits (bytes.append more) some unknown, tag
        | True =>
          let knownMore: Postgres.Wire.isKnown (Postgres.Wire.toNumber ((bytes.append more).take 1)) = True :=
            rewrite tag then known
          match headless: bytes.length < 5 with
            | False =>
              let head := Postgres.Wire.headAppend bytes more headless
              let headed := Postgres.Wire.reachedAppend bytes more 5 headless
              match bad: (Postgres.Wire.toNumber (bytes.slice 1 5) < 4
                ∨ limits.of (Postgres.Wire.toNumber (bytes.take 1)) < Postgres.Wire.toNumber (bytes.slice 1 5)) with
                | True =>
                  let badMore: (Postgres.Wire.toNumber ((bytes.append more).slice 1 5) < 4
                    ∨ limits.of (Postgres.Wire.toNumber ((bytes.append more).take 1))
                      < Postgres.Wire.toNumber ((bytes.append more).slice 1 5))
                    = True :=
                    rewrite tag, head then bad
                  rewrite Postgres.Wire.cutBadLength limits (bytes.append more) some knownMore headed badMore, tag, head
                | False =>
                  let sizedMore: (Postgres.Wire.toNumber ((bytes.append more).slice 1 5) < 4
                    ∨ limits.of (Postgres.Wire.toNumber ((bytes.append more).take 1))
                      < Postgres.Wire.toNumber ((bytes.append more).slice 1 5))
                    = False :=
                    rewrite tag, head then bad
                  match short: bytes.length < Postgres.Wire.toNumber (bytes.slice 1 5) + 1 with
                    | False =>
                      let arrivedMore: ((bytes.append more).length
                        < Postgres.Wire.toNumber ((bytes.append more).slice 1 5) + 1)
                        = False :=
                        rewrite head then
                          Postgres.Wire.reachedAppend bytes more (Postgres.Wire.toNumber (bytes.slice 1 5) + 1) short
                      rewrite Postgres.Wire.cutWhole limits
                            (bytes.append more)
                            some
                            knownMore
                            headed
                            sizedMore
                            arrivedMore,
                          tag,
                          head,
                          Postgres.Wire.bodyAppend bytes more
                            (Postgres.Wire.toNumber (bytes.slice 1 5) + 1)
                            headless
                            short,
                          Bytes.dropAppendWithin bytes more (Postgres.Wire.toNumber (bytes.slice 1 5) + 1) (arithmetic)

--| How many bytes a waiting cut waits for; 0 for one that isn't waiting.
def Postgres.Cut.need: Postgres.Cut → Nat
  | Short need => need
  | _ => 0

--| A cut that waits for `need` bytes goes on waiting for them while
--| fewer have come, so a reader needn't look again until then. `need` is
--| the first count at which the answer can change: one byte for the
--| type, five for the length, and then the whole message.
--|
--| By the case the waiting cut is in: in each, the bytes it looked at are
--| unchanged by `more`, and the test that made it wait still fails while
--| fewer than `need` bytes are there.
theorem Postgres.Wire.cutWaits ∀ (limits: Postgres.Limits) (bytes more: Bytes) (need: Nat)
    (waiting: Postgres.Wire.cut limits bytes = Short need)
    (fewer: (bytes.append more).length < need):
    Postgres.Wire.cut limits (bytes.append more) = Short need :=
  match none: bytes.length < 1, waiting with
    | True, waiting =>
      let same: 1 = need := Eq.cong Postgres.Cut.need waiting
      let empty: (bytes.append more).length < 1 := arithmetic
      Eq.trans (Postgres.Wire.cutEmpty limits (bytes.append more) empty) waiting
    | False, waiting =>
      let tag := Postgres.Wire.tagAppend bytes more none
      let some := Postgres.Wire.reachedAppend bytes more 1 none
      match known: Postgres.Wire.isKnown (Postgres.Wire.toNumber (bytes.take 1)), waiting with
        | False, waiting => cases
        | True, waiting =>
          let knownMore: Postgres.Wire.isKnown (Postgres.Wire.toNumber ((bytes.append more).take 1)) = True :=
            rewrite tag then known
          match headless: bytes.length < 5, waiting with
            | True, waiting =>
              let same: 5 = need := Eq.cong Postgres.Cut.need waiting
              let headlessMore: (bytes.append more).length < 5 := arithmetic
              Eq.trans (Postgres.Wire.cutHeadless limits (bytes.append more) some knownMore headlessMore) waiting
            | False, waiting =>
              let head := Postgres.Wire.headAppend bytes more headless
              let headed := Postgres.Wire.reachedAppend bytes more 5 headless
              match bad: (Postgres.Wire.toNumber (bytes.slice 1 5) < 4
                ∨ limits.of (Postgres.Wire.toNumber (bytes.take 1))
                  < Postgres.Wire.toNumber (bytes.slice 1 5)), waiting with
                | True, waiting => cases
                | False, waiting =>
                  let sizedMore: (Postgres.Wire.toNumber ((bytes.append more).slice 1 5) < 4
                    ∨ limits.of (Postgres.Wire.toNumber ((bytes.append more).take 1))
                      < Postgres.Wire.toNumber ((bytes.append more).slice 1 5))
                    = False :=
                    rewrite tag, head then bad
                  match short: bytes.length < Postgres.Wire.toNumber (bytes.slice 1 5) + 1, waiting with
                    | False, waiting => cases
                    | True, waiting =>
                      let same: Postgres.Wire.toNumber (bytes.slice 1 5) + 1 = need := Eq.cong Postgres.Cut.need waiting
                      let shortMore: (bytes.append more).length
                        < Postgres.Wire.toNumber ((bytes.append more).slice 1 5) + 1 :=
                        rewrite head then arithmetic
                      rewrite Postgres.Wire.cutShort limits
                            (bytes.append more)
                            some
                            knownMore
                            headed
                            sizedMore
                            shortMore,
                          head then
                        waiting

-- The reader

--| A message read is the same message with more bytes after it, and the
--| new bytes come after what it left: reading early or late gives one
--| answer.
theorem Postgres.readAppend ∀ (limits: Postgres.Limits) (bytes more: Bytes) (message: Postgres.Backend) (rest: Bytes)
    (read: Postgres.read bytes (limits := limits) = (Message message, rest)):
    Postgres.read (bytes.append more) (limits := limits) = (Message message, rest.append more) :=
  match cut: Postgres.Wire.cut limits bytes, read with
    | Short _, read => cases
    | Broken _, read => cases
    | Whole tag body left, read =>
      let settled: (Postgres.Wire.cut limits bytes).isWaiting = False := rewrite cut
      let grown: Postgres.Wire.cut limits (bytes.append more) = Whole tag body (left.append more) :=
        Eq.trans (Postgres.Wire.cutAppend limits bytes more settled) (rewrite cut)
      match decoded: Postgres.Backend.decode tag body, read with
        | None, read => cases
        | Some first, read =>
          let grownRead: Postgres.read (bytes.append more) (limits := limits) = (Message first, left.append more) :=
            rewrite grown, decoded
          Eq.trans grownRead (Eq.cong (pair => (pair.fst, pair.snd.append more)) read)

--| What holds of a reader between askings, `all` being every byte fed
--| to it since the last message it gave, in order: it hasn't refused, the
--| bytes it holds are those, its count of them is right, and it waits for
--| `need` bytes only where the cut of them waits until then.
type Postgres.Reader.Tracks (limits: Postgres.Limits) (reader: Postgres.Reader) (all: Bytes): Prop = {
  limited: reader.limits = limits,
  open: reader.refused = None,
  joined: reader.joined = all,
  sized: reader.size = all.length,
  patient: ∀ (more: Bytes) => (all.append more).length < reader.need
    → Postgres.Wire.cut limits (all.append more) = Short reader.need
}

--| A reader that has been fed nothing tracks no bytes.
theorem Postgres.Reader.startTracks ∀ (limits: Postgres.Limits):
    Postgres.Reader.Tracks limits (Postgres.Reader.start (limits := limits)) Bytes.empty :=
  {
    limited = byComputing,
    open = byComputing,
    joined = byComputing,
    sized = byComputing,
    patient = more => fewer => Postgres.Wire.cutEmpty limits (Bytes.empty.append more) fewer
  }

--| What a reader that hasn't refused becomes when fed.
theorem Postgres.Reader.feedOpen ∀ (reader: Postgres.Reader) (piece: Bytes)
    (open: reader.refused = None):
    reader.feed piece = { reader | pieces = [piece, ..reader.pieces], size = reader.size + piece.length } :=
  match reader, open with | { limits, held, pieces, size, need, refused = None }, _ => byComputing

--| The bytes a reader holds after a piece arrives are those it held and
--| then the piece.
theorem Postgres.Reader.joinedFed ∀ (reader: Postgres.Reader) (piece: Bytes):
    ({ reader | pieces = [piece, ..reader.pieces], size = reader.size + piece.length }: Postgres.Reader).joined
      = reader.joined.append piece :=
  match pieces: reader.pieces with
    | [] =>
      Bytes.toListInjective
        (Bytes.concat [reader.held, piece])
        (reader.held.append piece)
        (Eq.cong (List.append reader.held.toList) (List.appendNil piece.toList))
    | [newest, ..older] =>
      rewrite List.reverseCons piece [newest, ..older] then
        Bytes.concatSnoc [reader.held, ..[newest, ..older].reverse] piece

--| Feeding a reader keeps it tracking: the piece comes after the bytes
--| it tracked.
theorem Postgres.Reader.feedTracks ∀ (limits: Postgres.Limits) (reader: Postgres.Reader) (all piece: Bytes)
    (tracks: Postgres.Reader.Tracks limits reader all):
    Postgres.Reader.Tracks limits (reader.feed piece) (all.append piece) :=
  rewrite Postgres.Reader.feedOpen reader piece tracks.open then
    {
      limited = tracks.limited,
      open = tracks.open,
      joined = Eq.trans (Postgres.Reader.joinedFed reader piece) (Eq.cong (.append piece) tracks.joined),
      sized = rewrite tracks.sized then (Bytes.lengthAppend all piece).flipped,
      patient = more =>
        fewer =>
          rewrite Bytes.appendAssoc all piece more then
            tracks.patient (piece.append more) (rewrite <- Bytes.appendAssoc all piece more then fewer)
    }

--| A reader's answer `got`, and the reader it leaves, are what
--| [`Postgres.read`] of `all` calls for: the same reading; after `More` a
--| reader still tracking `all`; after a message one tracking the bytes
--| after it; after a refusal one that has refused.
def Postgres.Reader.Answers (limits: Postgres.Limits) (all: Bytes) (got: (Postgres.Reading, Postgres.Reader)): Prop :=
  match Postgres.read all (limits := limits) with
    | (More, _) => got.fst = More ∧ Postgres.Reader.Tracks limits got.snd all
    | (Message message, rest) => got.fst = Message message ∧ Postgres.Reader.Tracks limits got.snd rest
    | (Refused why, _) => got.fst = Refused why ∧ got.snd.refused = Some why

--| A look at all the bytes a reader holds answers as [`Postgres.read`]
--| does.
theorem Postgres.Reader.lookAnswers ∀ (limits: Postgres.Limits) (reader: Postgres.Reader) (all: Bytes)
    (limited: reader.limits = limits)
    (open: reader.refused = None)
    (sized: reader.size = all.length):
    Postgres.Reader.Answers limits all (reader.look all) :=
  rewrite limited then
    (match cut: Postgres.Wire.cut limits all with
      | Short need => Both byComputing {
        limited,
        open,
        joined = byComputing,
        sized,
        patient = more => fewer => Postgres.Wire.cutWaits limits all more need cut fewer
      }
      | Broken why => Both byComputing byComputing
      | Whole tag body rest =>
        match decoded: Postgres.Backend.decode tag body with
          | None => Both byComputing byComputing
          | Some message => Both byComputing {
            limited,
            open,
            joined = byComputing,
            sized = byComputing,
            patient = more => fewer => Postgres.Wire.cutEmpty limits (rest.append more) fewer
          })

--| However the bytes reached it, a reader's next answer is
--| [`Postgres.read`]'s of all it was fed since its last message, and it
--| goes on tracking what that leaves. `Postgres.read` knows nothing of
--| pieces, so how the bytes were cut makes no difference to any answer.
--|
--| Where the reader doesn't look, because fewer than `need` bytes have
--| come, the cut it remembers still waits ([`Postgres.Wire.cutWaits`]);
--| where it looks, it looks at all the bytes
--| ([`Postgres.Reader.lookAnswers`]).
theorem Postgres.Reader.nextAgrees ∀ (limits: Postgres.Limits) (reader: Postgres.Reader) (all: Bytes)
    (tracks: Postgres.Reader.Tracks limits reader all):
    Postgres.Reader.Answers limits all reader.next :=
  rewrite tracks.open then
    (match waits: reader.size < reader.need with
      | True =>
        let fewer: (all.append Bytes.empty).length < reader.need :=
          rewrite Bytes.appendEmpty all, <- tracks.sized then waits
        let short: Postgres.Wire.cut limits all = Short reader.need :=
          rewrite <- Bytes.appendEmpty all then tracks.patient Bytes.empty fewer
        rewrite short then Both byComputing tracks
      | False =>
        rewrite tracks.joined then
          Postgres.Reader.lookAnswers limits reader all tracks.limited tracks.open tracks.sized)

-- What is written is read back

--| A number under 256 is read back from its one byte.
theorem Postgres.Wire.toNumberByte ∀ (n: Nat) (small: n < 256): Postgres.Wire.toNumber (Postgres.Wire.number 1 n) = n :=
  arithmetic [Nat.modSmall n 256 small, Nat.modSmall (n % 256) 256 (Nat.modLt n 256)]

--| A number under 2^32 is read back from its four bytes.
theorem Postgres.Wire.toNumberInt32 ∀ (n: Nat)
    (small: n < 4294967296):
    Postgres.Wire.toNumber (Postgres.Wire.int32 n) = n :=
  arithmetic [
    Nat.divModEq n 256,
    Nat.divModEq (n / 256) 256,
    Nat.divModEq (n / 256 / 256) 256,
    Nat.modSmall (n / 256 / 256 / 256) 256 (arithmetic),
    Nat.modSmall (n % 256) 256 (Nat.modLt n 256),
    Nat.modSmall (n / 256 % 256) 256 (Nat.modLt (n / 256) 256),
    Nat.modSmall (n / 256 / 256 % 256) 256 (Nat.modLt (n / 256 / 256) 256),
    Nat.modSmall (n / 256 / 256 / 256 % 256) 256 (Nat.modLt (n / 256 / 256 / 256) 256)
  ]

--| A message is its type byte, then its length, then its body.
theorem Postgres.Wire.framedParts ∀ (tag: Nat) (body: Bytes):
    Postgres.Wire.framed tag body
      = ((Postgres.Wire.number 1 tag).append (Postgres.Wire.int32 (body.length + 4))).append body :=
  Bytes.toListInjective
    (Postgres.Wire.framed tag body)
    (((Postgres.Wire.number 1 tag).append (Postgres.Wire.int32 (body.length + 4))).append body)
    (Eq.cong
      (tail => [Byte.wrap (tag % 256), ..List.append (Postgres.Wire.int32 (body.length + 4)).toList tail])
      (List.appendNil body.toList))

--| What is written is read back: a message of a known type whose length
--| is within the limit for its type (and fits the four bytes that carry
--| it) is cut off the bytes it starts as its type and its body, leaving
--| exactly what came after it.
--|
--| The bytes are the type byte, the four of the length, the body and the
--| rest, joined; each part is taken back by its length, and the two
--| numbers read back as written.
theorem Postgres.Wire.cutFramed ∀ (limits: Postgres.Limits) (tag: Nat) (body more: Bytes)
    (known: Postgres.Wire.isKnown tag = True)
    (byte: tag < 256)
    (fits: body.length + 4 ≤ limits.of tag)
    (small: body.length + 4 < 4294967296):
    Postgres.Wire.cut limits ((Postgres.Wire.framed tag body).append more) = Whole tag body more :=
  let first := Postgres.Wire.number 1 tag
  let length := Postgres.Wire.int32 (body.length + 4)
  let head := first.append length
  let whole := (head.append body).append more
  let long: whole.length = 5 + body.length + more.length :=
    arithmetic [Bytes.lengthAppend (head.append body) more, Bytes.lengthAppend head body]
  let typed: whole.take 1 = first :=
    rewrite Bytes.appendAssoc head body more, Bytes.appendAssoc first length (body.append more) then
      Bytes.takeAppendLength first (length.append (body.append more))
  let lengthed: whole.slice 1 5 = length :=
    rewrite Bytes.appendAssoc head body more,
        Bytes.appendAssoc first length (body.append more),
        Bytes.dropAppendLength first (length.append (body.append more)) then
      Bytes.takeAppendLength length (body.append more)
  let tagged: Postgres.Wire.toNumber (whole.take 1) = tag := rewrite typed then Postgres.Wire.toNumberByte tag byte
  let counted: Postgres.Wire.toNumber (whole.slice 1 5) = body.length + 4 :=
    rewrite lengthed then Postgres.Wire.toNumberInt32 (body.length + 4) small
  let some: (whole.length < 1) = False := Nat.leqFalseOfLess 1 (Succ whole.length) (arithmetic)
  let headed: (whole.length < 5) = False := Nat.leqFalseOfLess 5 (Succ whole.length) (arithmetic)
  let knownTag: Postgres.Wire.isKnown (Postgres.Wire.toNumber (whole.take 1)) = True := rewrite tagged then known
  let sized: (Postgres.Wire.toNumber (whole.slice 1 5) < 4
    ∨ limits.of (Postgres.Wire.toNumber (whole.take 1)) < Postgres.Wire.toNumber (whole.slice 1 5))
    = False :=
    rewrite tagged, counted then
      Bool.orFalseIntro
        (body.length + 4 < 4)
        (limits.of tag < body.length + 4)
        (Nat.leqFalseOfLess 4 (Succ (body.length + 4)) (arithmetic))
        (Nat.leqFalseOfLess (body.length + 4) (Succ (limits.of tag)) (arithmetic))
  let arrived: (whole.length < Postgres.Wire.toNumber (whole.slice 1 5) + 1) = False :=
    rewrite counted then Nat.leqFalseOfLess (body.length + 4 + 1) (Succ whole.length) (arithmetic)
  let bodied: whole.slice 5 (body.length + 4 + 1) = body :=
    rewrite Bytes.appendAssoc head body more, Bytes.dropAppendLength head (body.append more) then
      Bytes.takeAppendLength body more
  let rested: whole.drop (body.length + 4 + 1) = more := Bytes.dropAppendLength (head.append body) more
  rewrite Postgres.Wire.framedParts tag body,
      Postgres.Wire.cutWhole limits whole some knownTag headed sized arrived,
      tagged,
      counted,
      bodied,
      rested

-- Examples: the cases whose conditions a search doesn't meet by chance do apply

--| ReadyForQuery without its last byte waits for it.
theorem Postgres.WireLaw.Tests.shortApplies: Postgres.Wire.cut Postgres.Limits.default (Bytes.fromNats [90, 0, 0, 0, 5])
      = Short 6 :=
  Postgres.Wire.cutShort Postgres.Limits.default
    (Bytes.fromNats [90, 0, 0, 0, 5])
    byComputing
    byComputing
    byComputing
    byComputing
    byComputing

--| ReadyForQuery, and a byte after it.
theorem Postgres.WireLaw.Tests.wholeApplies: Postgres.Wire.cut Postgres.Limits.default
      (Bytes.fromNats [90, 0, 0, 0, 5, 73, 49])
      = Whole 90 (Bytes.fromNats [73]) (Bytes.fromNats [49]) :=
  Postgres.Wire.cutWhole Postgres.Limits.default
    (Bytes.fromNats [90, 0, 0, 0, 5, 73, 49])
    byComputing
    byComputing
    byComputing
    byComputing
    byComputing
