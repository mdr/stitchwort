//! A `Bytes` (std/Bytes/Bytes.sw) at run time (docs/proposals/http.md §1).
//!
//! A [`Bytes`] is a reference to a shared buffer and the start and length of
//! its part of that buffer, as a [`crate::text::Text`] is: asking the
//! length, reading a byte and cutting a piece out (`take`, `drop`, `slice`,
//! `uncons`) are arithmetic on two numbers, and a piece shares its buffer
//! rather than copying it. Nothing is validated: any bytes are a `Bytes`.
//!
//! **Pieces keep their buffer alive.** A short piece of a long buffer is
//! copied instead ([`COPY_AT_MOST`], [`COPY_FROM`], the text rule), so that a
//! header's value kept from a large request doesn't hold the whole request.

use std::fmt;
use std::rc::Rc;
use std::sync::atomic::{AtomicI64, Ordering};

pub use crate::text::{COPY_AT_MOST, COPY_FROM};

/// The most bytes a `Bytes` can hold (its length is a `u32`). Every
/// operation that builds one from pieces checks its result against this
/// before allocating, and ends the run with a resource error
/// ([`crate::prims::bytes_build_cost`]); [`Bytes::whole`]'s panic is for a
/// check that was missed.
pub const MAX_LEN: usize = u32::MAX as usize;

/// A buffer of bytes, counted while it lives if it holds memory, so that a
/// test can tell that native code freed every one ([`live_buffers`]).
struct Buffer(Vec<u8>);

static LIVE: AtomicI64 = AtomicI64::new(0);

/// How many buffers that hold memory are alive, on every thread of the
/// process (a run has its own thread, so a count kept by thread would miss
/// it). An empty buffer isn't counted: each thread keeps one for as long as
/// it runs. A test that compares two readings needs the process to itself,
/// which nextest gives each test and plain `cargo test` doesn't.
pub fn live_buffers() -> i64 {
    LIVE.load(Ordering::Relaxed)
}

impl Buffer {
    fn new(bytes: Vec<u8>) -> Buffer {
        if bytes.capacity() != 0 {
            LIVE.fetch_add(1, Ordering::Relaxed);
        }
        Buffer(bytes)
    }
}

impl Drop for Buffer {
    fn drop(&mut self) {
        // A buffer never changes, so its capacity is what `new` saw.
        if self.0.capacity() != 0 {
            LIVE.fetch_sub(1, Ordering::Relaxed);
        }
    }
}

/// A run of bytes: its buffer, and where its bytes are in it.
///
/// `repr(C)`, so that the buffer's `Rc` is a `Value::Bytes`'s word at byte
/// 8, as every owning value's is, with the start and length after it at
/// bytes 16 and 20 (`crate::native_abi::probe_layout` checks this). Native
/// code copies and counts its references and never looks inside it.
#[derive(Clone)]
#[repr(C)]
pub struct Bytes {
    buffer: Rc<Buffer>,
    start: u32,
    len: u32,
}

thread_local! {
    /// The empty buffer, shared, so that an empty result never allocates.
    static EMPTY: Rc<Buffer> = Rc::new(Buffer::new(Vec::new()));
}

/// Where the non-empty `wanted` first begins in `bytes`, by Knuth, Morris
/// and Pratt's search: each byte of `bytes` is read once, against a table
/// of how much of `wanted` still matches after a mismatch, so the work is
/// the two lengths added, never multiplied.
fn find_without_backing_up(bytes: &[u8], wanted: &[u8]) -> Option<usize> {
    // `resume[i]`: the length of the longest proper prefix of
    // `wanted[..=i]` that is also its suffix.
    let mut resume = vec![0usize; wanted.len()];
    let mut matched = 0;
    for i in 1..wanted.len() {
        while matched > 0 && wanted[i] != wanted[matched] {
            matched = resume[matched - 1];
        }
        if wanted[i] == wanted[matched] {
            matched += 1;
        }
        resume[i] = matched;
    }
    let mut matched = 0;
    for (i, byte) in bytes.iter().enumerate() {
        while matched > 0 && *byte != wanted[matched] {
            matched = resume[matched - 1];
        }
        if *byte == wanted[matched] {
            matched += 1;
        }
        if matched == wanted.len() {
            return Some(i + 1 - matched);
        }
    }
    None
}

impl Bytes {
    /// The whole of a new buffer.
    pub fn whole(buffer: Vec<u8>) -> Bytes {
        if buffer.is_empty() {
            return Bytes::empty();
        }
        let len = buffer.len();
        let Ok(len) = u32::try_from(len) else {
            panic!("internal error: {len} bytes, more than a `Bytes` can hold (2^32 - 1)")
        };
        Bytes {
            buffer: Rc::new(Buffer::new(buffer)),
            start: 0,
            len,
        }
    }

    pub fn empty() -> Bytes {
        Bytes {
            buffer: EMPTY.with(Rc::clone),
            start: 0,
            len: 0,
        }
    }

    /// How many bytes it has.
    #[inline]
    pub fn len(&self) -> usize {
        self.len as usize
    }

    #[inline]
    pub fn is_empty(&self) -> bool {
        self.len == 0
    }

    /// Its bytes, in order.
    #[inline]
    pub fn as_slice(&self) -> &[u8] {
        &self.buffer.0[self.start as usize..self.start as usize + self.len as usize]
    }

    /// The byte at `index`, if it has that many.
    #[inline]
    pub fn get(&self, index: usize) -> Option<u8> {
        self.as_slice().get(index).copied()
    }

    /// The bytes from `from` up to (not including) `to`, which must be in
    /// order and within it.
    pub fn slice(&self, from: usize, to: usize) -> Bytes {
        assert!(
            from <= to && to <= self.len(),
            "internal error: the piece {from}..{to} of {} bytes",
            self.len()
        );
        if from == 0 && to == self.len() {
            return self.clone();
        }
        let len = to - from;
        if len == 0 {
            return Bytes::empty();
        }
        if len <= COPY_AT_MOST && self.buffer.0.len() >= COPY_FROM {
            return Bytes::whole(self.as_slice()[from..to].to_vec());
        }
        Bytes {
            buffer: Rc::clone(&self.buffer),
            start: self.start + from as u32,
            len: len as u32,
        }
    }

    /// The bytes after the first `n` (none past the end).
    pub fn skip(&self, n: usize) -> Bytes {
        self.slice(n.min(self.len()), self.len())
    }

    /// The first `n` bytes (all of them past the end).
    pub fn prefix(&self, n: usize) -> Bytes {
        self.slice(0, n.min(self.len()))
    }

    /// The pieces one after another, in one new buffer (an empty result, or
    /// the only piece with any bytes, allocates nothing).
    pub fn concat<'a>(pieces: impl Iterator<Item = &'a Bytes> + Clone) -> Bytes {
        let mut total = 0usize;
        let mut filled = 0usize;
        let mut only = None;
        for piece in pieces.clone() {
            if !piece.is_empty() {
                filled += 1;
                total += piece.len();
                only = Some(piece);
            }
        }
        match (filled, only) {
            (0, _) | (_, None) => Bytes::empty(),
            (1, Some(piece)) => piece.clone(),
            _ => {
                let mut buffer = Vec::with_capacity(total);
                for piece in pieces {
                    buffer.extend_from_slice(piece.as_slice());
                }
                Bytes::whole(buffer)
            }
        }
    }

    /// The first position at or after `from` where `wanted` begins, as
    /// `Bytes.find` defines it: `None` when `from` is past the end, and the
    /// empty `wanted` begins at `from`. Linear in the two lengths, whatever
    /// the bytes: `wanted` may come from the input (a multipart boundary).
    pub fn find(&self, from: usize, wanted: &[u8]) -> Option<usize> {
        let bytes = self.as_slice();
        if from > bytes.len() {
            return None;
        }
        let rest = &bytes[from..];
        let Some((&first, more)) = wanted.split_first() else {
            return Some(from);
        };
        if wanted.len() > rest.len() {
            return None;
        }
        // The candidates are the places the first byte is, which the
        // standard library finds a word at a time. A candidate that fails
        // late was work thrown away (`aaaa…` searched for `aa…ab` fails
        // every one at its last byte), so past a budget of it the search
        // goes on with one that never looks back.
        let last = rest.len() - wanted.len();
        let budget = 64 + 4 * wanted.len();
        let mut wasted = 0;
        let mut at = 0;
        while at <= last {
            let found = rest[at..=last].iter().position(|b| *b == first)?;
            at += found;
            let tail = &rest[at + 1..at + wanted.len()];
            let same = tail.iter().zip(more).take_while(|(a, b)| a == b).count();
            if same == more.len() {
                return Some(from + at);
            }
            at += 1;
            wasted += same + 1;
            if wasted > budget {
                return find_without_backing_up(&rest[at..], wanted).map(|found| from + at + found);
            }
        }
        None
    }

    /// Where its buffer is, for the check of the layout native code reads.
    pub(crate) fn buffer_address(&self) -> *const u8 {
        Rc::as_ptr(&self.buffer).cast()
    }

    /// How many `Bytes` share its buffer (for the machine's own checks and
    /// the tests of slices that outlive what they were cut from).
    pub fn references(&self) -> usize {
        Rc::strong_count(&self.buffer)
    }

    /// How long its buffer is: more than its own length for a piece that
    /// shares one.
    pub fn buffer_len(&self) -> usize {
        self.buffer.0.len()
    }
}

impl From<&[u8]> for Bytes {
    fn from(bytes: &[u8]) -> Bytes {
        Bytes::whole(bytes.to_vec())
    }
}

impl From<Vec<u8>> for Bytes {
    fn from(bytes: Vec<u8>) -> Bytes {
        Bytes::whole(bytes)
    }
}

impl PartialEq for Bytes {
    fn eq(&self, other: &Bytes) -> bool {
        self.as_slice() == other.as_slice()
    }
}

impl Eq for Bytes {}

impl fmt::Debug for Bytes {
    fn fmt(&self, f: &mut fmt::Formatter<'_>) -> fmt::Result {
        write!(f, "Bytes({:?})", self.as_slice())
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    fn long() -> Bytes {
        Bytes::whole((0..2000u32).map(|i| (i % 251) as u8).collect())
    }

    #[test]
    fn a_piece_shares_its_buffer_and_a_short_piece_of_a_long_one_is_copied() {
        let whole = long();
        let piece = whole.slice(10, 500);
        assert_eq!(whole.references(), 2);
        assert_eq!(piece.as_slice(), &whole.as_slice()[10..500]);
        // A piece of a piece is cut from the same buffer, at the right place.
        let inner = piece.slice(5, 105);
        assert_eq!(whole.references(), 3);
        assert_eq!(inner.as_slice(), &whole.as_slice()[15..115]);
        let short = piece.slice(3, 3 + COPY_AT_MOST);
        assert_eq!(whole.references(), 3, "a short piece is a copy");
        assert_eq!(short.buffer_len(), COPY_AT_MOST);
        assert_eq!(short.as_slice(), &whole.as_slice()[13..13 + COPY_AT_MOST]);
        // The pieces outlive what they were cut from.
        let expected = whole.as_slice()[15..115].to_vec();
        drop(whole);
        drop(piece);
        assert_eq!(inner.references(), 1);
        assert_eq!(inner.as_slice(), &expected[..]);
        // A short buffer's pieces share it whatever their length.
        let small = Bytes::from(&b"hello"[..]);
        let cut = small.slice(1, 3);
        assert_eq!(small.references(), 2);
        assert_eq!(cut.as_slice(), b"el");
    }

    #[test]
    fn whole_empty_and_out_of_range_pieces() {
        let b = Bytes::from(&b"hello"[..]);
        assert_eq!(b.slice(0, 5).references(), 2, "the whole is the same piece");
        assert!(b.slice(2, 2).is_empty());
        assert!(b.skip(9).is_empty());
        assert_eq!(b.prefix(9).as_slice(), b"hello");
        assert_eq!(b.get(4), Some(b'o'));
        assert_eq!(b.get(5), None);
        assert_eq!(b.skip(1).get(0), Some(b'e'));
    }

    #[test]
    fn concat_copies_once_and_keeps_a_lone_piece() {
        let (a, b) = (Bytes::from(&b"ab"[..]), Bytes::from(&b"\xffcd"[..]));
        let empty = Bytes::empty();
        assert_eq!(
            Bytes::concat([&a, &empty, &b].into_iter()).as_slice(),
            b"ab\xffcd"
        );
        let alone = Bytes::concat([&empty, &a, &empty].into_iter());
        assert_eq!(a.references(), 2, "the only piece with bytes is shared");
        assert_eq!(alone, a);
        assert!(Bytes::concat([&empty, &empty].into_iter()).is_empty());
        assert!(Bytes::concat(std::iter::empty()).is_empty());
    }

    #[test]
    fn find_agrees_with_a_plain_search() {
        let plain = |bytes: &[u8], from: usize, wanted: &[u8]| {
            if from > bytes.len() {
                return None;
            }
            (from..=bytes.len()).find(|i| bytes[*i..].starts_with(wanted))
        };
        let texts: [&[u8]; 5] = [b"", b"a", b"aab", b"abababc\r\n\r\n", b"\xff\x00\xff\xff"];
        let wanteds: [&[u8]; 7] = [b"", b"a", b"ab", b"abc", b"\r\n\r\n", b"\xff\xff", b"b"];
        for text in texts {
            let bytes = Bytes::from(text);
            for wanted in wanteds {
                for from in 0..text.len() + 2 {
                    assert_eq!(
                        bytes.find(from, wanted),
                        plain(text, from, wanted),
                        "{text:?} from {from} for {wanted:?}"
                    );
                }
            }
        }
    }

    /// Inputs whose candidates fail late, long enough to pass the budget
    /// and finish in the search that doesn't back up: the same answers.
    #[test]
    fn find_agrees_with_a_plain_search_when_candidates_fail_late() {
        let plain = |bytes: &[u8], from: usize, wanted: &[u8]| {
            (from..=bytes.len()).find(|i| bytes[*i..].starts_with(wanted))
        };
        let run = |unit: &[u8], times: usize, end: &[u8]| {
            let mut out = unit.repeat(times);
            out.extend_from_slice(end);
            out
        };
        let texts = [
            run(b"a", 3000, b""),
            run(b"a", 3000, b"b"),
            run(b"ab", 1500, b"abc"),
            run(b"aab", 1000, b"aaab"),
            run(b"\xff\x00", 1200, b"\xff\xff"),
        ];
        let wanteds = [
            run(b"a", 40, b"b"),
            run(b"a", 400, b""),
            run(b"ab", 30, b"c"),
            run(b"ab", 30, b"abc"),
            run(b"aab", 20, b"aaab"),
            run(b"\xff\x00", 50, b"\xff\xff"),
            run(b"a", 2999, b"b"),
        ];
        for text in &texts {
            let bytes = Bytes::from(&text[..]);
            for wanted in &wanteds {
                for from in [
                    0,
                    1,
                    7,
                    text.len() / 2,
                    text.len().saturating_sub(41),
                    text.len(),
                ] {
                    assert_eq!(
                        bytes.find(from, wanted),
                        plain(text, from, wanted),
                        "{} bytes from {from} for {} bytes",
                        text.len(),
                        wanted.len()
                    );
                }
            }
        }
    }
}
