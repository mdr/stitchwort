//! `Bytes` in the reference interpreter: each native as the definition it
//! replaces reads (std/Bytes/Bytes.sw, core/Bytes.sw, core/BytesInstances.sw
//! and std/Crypto/Crypto.sw), on the plain list of bytes.
//!
//! Nothing here may call the runtime's own `Bytes` or crypto code, or the
//! crates and `std` functions it uses (`sha2`, `hmac`, `from_utf8`,
//! `from_utf8_lossy`): the tests compare the two readings, and a shared one
//! would agree with itself.

use num_bigint::BigUint;
use stitchwort_rt::natives::BytesNative;

use super::{R, V, boolean, ctor, decision, list, none, some};

/// A `Byte` is a record of one run-time field, so it is its number.
fn byte(b: u8) -> V {
    V::Nat(BigUint::from(b))
}

fn bytes(list: Vec<u8>) -> V {
    V::Bytes(list.into())
}

/// `{ fst = a, snd = b }`.
fn pair(a: V, b: V) -> V {
    ctor(0, vec![a, b])
}

/// A list value's elements, each read by `item`.
fn elements<T>(value: &V, item: impl Fn(&V) -> R<T>) -> R<Vec<T>> {
    let mut out = Vec::new();
    let mut rest = value.clone();
    loop {
        rest = match rest {
            V::Ctor(0, _) => return Ok(out),
            V::Ctor(1, cell) => {
                out.push(item(&cell[0])?);
                cell[1].clone()
            }
            other => return Err(format!("expected a List, got {other:?}")),
        };
    }
}

pub fn native(op: BytesNative, args: &[V]) -> R<V> {
    let of = |v: &V| match v {
        V::Bytes(b) => Ok(b.clone()),
        other => Err(format!("Bytes{op:?}: expected a Bytes, got {other:?}")),
    };
    let nat = |v: &V| match v {
        V::Nat(n) => Ok(n.clone()),
        other => Err(format!("Bytes{op:?}: expected a Nat, got {other:?}")),
    };
    Ok(match op {
        // The constructor `{ toList = list }`, and its field. A `Byte`'s
        // proof says its number is under 256, so a bigger one is a mistake
        // of the lowering's, not a number to wrap.
        BytesNative::FromList => bytes(elements(&args[0], |v| {
            u8::try_from(nat(v)?).map_err(|_| "a Byte over 255".to_string())
        })?),
        BytesNative::ToList => list(of(&args[0])?.iter().map(|b| byte(*b)).collect()),
        // `List.length bytes.toList`.
        BytesNative::Length => V::Nat(BigUint::from(of(&args[0])?.len())),
        // `List.get bytes.toList index`: `None` past the end.
        BytesNative::Get => match of(&args[0])?.get(count(&nat(&args[1])?)) {
            Some(b) => some(byte(*b)),
            None => none(),
        },
        BytesNative::Take => bytes(take(&of(&args[0])?, &nat(&args[1])?).to_vec()),
        BytesNative::Drop => bytes(drop(&of(&args[0])?, &nat(&args[1])?).to_vec()),
        // `bytes.drop from |> .take (to - from)`, the subtraction stopping
        // at 0.
        BytesNative::Slice => {
            let (from, to) = (nat(&args[1])?, nat(&args[2])?);
            let length = if to > from {
                &to - &from
            } else {
                BigUint::ZERO
            };
            bytes(take(drop(&of(&args[0])?, &from), &length).to_vec())
        }
        BytesNative::Uncons => match &*of(&args[0])? {
            [] => none(),
            [first, rest @ ..] => some(pair(byte(*first), bytes(rest.to_vec()))),
        },
        BytesNative::Append => bytes([&*of(&args[0])?, &*of(&args[1])?].concat()),
        BytesNative::Concat => bytes(elements(&args[0], of)?.concat()),
        BytesNative::StartsWith => boolean(starts_with(&of(&args[0])?, &of(&args[1])?)),
        BytesNative::Find => match find(&of(&args[0])?, &nat(&args[1])?, &of(&args[2])?) {
            Some(at) => some(V::Nat(at.into())),
            None => none(),
        },
        // Whether the two lists are equal.
        BytesNative::DecEq => decision(of(&args[0])? == of(&args[1])?),
        BytesNative::Utf8 => match &args[0] {
            V::Text(t) => bytes(t.chars().flat_map(char_utf8).collect()),
            other => return Err(format!("BytesUtf8: expected a Text, got {other:?}")),
        },
        BytesNative::ToText => match decode_utf8(&of(&args[0])?) {
            Some(text) => some(V::Text(text.into())),
            None => none(),
        },
        BytesNative::ToTextLossy => V::Text(decode_lossy(&of(&args[0])?).into()),
        BytesNative::Sha256 => bytes(sha256(&of(&args[0])?)),
        BytesNative::HmacSha256 => bytes(hmac_sha256(&of(&args[0])?, &of(&args[1])?)),
        BytesNative::Pbkdf2HmacSha256 => {
            let iterations = count(&nat(&args[2])?);
            if iterations > 1 << 16 {
                return Err("unsupported: a huge `Crypto.pbkdf2HmacSha256`".into());
            }
            bytes(pbkdf2_hmac_sha256(
                &of(&args[0])?,
                &of(&args[1])?,
                iterations,
            ))
        }
        // `a == b`.
        BytesNative::SameBytes => boolean(of(&args[0])? == of(&args[1])?),
        BytesNative::Xor => bytes(xor(&of(&args[0])?, &of(&args[1])?)),
    })
}

/// A `Nat` as a position: one too big for a `usize` is past the end of any
/// list.
fn count(n: &BigUint) -> usize {
    usize::try_from(n).unwrap_or(usize::MAX)
}

/// `List.take`: all of them if there are fewer.
fn take<'a>(list: &'a [u8], n: &BigUint) -> &'a [u8] {
    &list[..count(n).min(list.len())]
}

/// `List.drop`: none if there are fewer.
fn drop<'a>(list: &'a [u8], n: &BigUint) -> &'a [u8] {
    &list[count(n).min(list.len())..]
}

/// `List.startsWith`: every list starts with the empty one.
fn starts_with(list: &[u8], prefix: &[u8]) -> bool {
    match (list, prefix) {
        (_, []) => true,
        ([], _) => false,
        ([x, list @ ..], [y, prefix @ ..]) => x == y && starts_with(list, prefix),
    }
}

/// `Bytes.find` and its `Bytes.findIn`: nothing if `from` is past the end,
/// and at the end itself only an empty `wanted` is found.
fn find(list: &[u8], from: &BigUint, wanted: &[u8]) -> Option<usize> {
    if *from > BigUint::from(list.len()) {
        return None;
    }
    let mut at = count(from);
    let mut rest = drop(list, from);
    loop {
        if starts_with(rest, wanted) {
            return Some(at);
        }
        rest = rest.get(1..)?;
        at += 1;
    }
}

/// `Char.utf8` (core/IO.sw).
fn char_utf8(c: char) -> Vec<u8> {
    let n = u32::from(c);
    let bytes = if n <= 127 {
        vec![n]
    } else if n <= 2047 {
        vec![192 + n / 64, 128 + n % 64]
    } else if n <= 65535 {
        vec![224 + n / 4096, 128 + n / 64 % 64, 128 + n % 64]
    } else {
        vec![
            240 + n / 262144,
            128 + n / 4096 % 64,
            128 + n / 64 % 64,
            128 + n % 64,
        ]
    };
    // `Byte.wrap`.
    bytes.into_iter().map(|b| (b % 256) as u8).collect()
}

/// `Bytes.isContinuation`.
fn continues(byte: u32) -> bool {
    (128..=191).contains(&byte)
}

/// `Bytes.decodeUtf8`, its recursion on the rest as a loop: `None` as soon
/// as a part is ill formed.
fn decode_utf8(list: &[u8]) -> Option<String> {
    let numbers: Vec<u32> = list.iter().map(|b| u32::from(*b)).collect();
    let mut out = String::new();
    let mut rest = &numbers[..];
    while let [lead, rest1 @ ..] = rest {
        let code;
        if *lead < 128 {
            (code, rest) = (*lead, rest1);
        } else {
            let [second, rest2 @ ..] = rest1 else {
                return None;
            };
            if !continues(*second) {
                return None;
            }
            if (194..=223).contains(lead) {
                (code, rest) = ((lead - 192) * 64 + (second - 128), rest2);
            } else {
                let [third, rest3 @ ..] = rest2 else {
                    return None;
                };
                if !continues(*third) {
                    return None;
                }
                if (224..=239).contains(lead) {
                    let n = (lead - 224) * 4096 + (second - 128) * 64 + (third - 128);
                    if n < 2048 {
                        return None;
                    }
                    (code, rest) = (n, rest3);
                } else {
                    let [fourth, rest4 @ ..] = rest3 else {
                        return None;
                    };
                    if !continues(*fourth) || !(240..=244).contains(lead) {
                        return None;
                    }
                    let n = (lead - 240) * 262144
                        + (second - 128) * 4096
                        + (third - 128) * 64
                        + (fourth - 128);
                    if n < 65536 {
                        return None;
                    }
                    (code, rest) = (n, rest4);
                }
            }
        }
        // `Bytes.decoded`: the code must be a scalar value.
        out.push(char::from_u32(code)?);
    }
    Some(out)
}

/// `Bytes.secondOfThree`.
fn second_of_three(lead: u32, second: u32) -> bool {
    let least = if lead <= 224 { 160 } else { 128 };
    let most = if lead <= 236 {
        191
    } else if lead <= 237 {
        159
    } else {
        191
    };
    least <= second && second <= most
}

/// `Bytes.secondOfFour`.
fn second_of_four(lead: u32, second: u32) -> bool {
    let least = if lead <= 240 { 144 } else { 128 };
    let most = if lead <= 243 { 191 } else { 143 };
    least <= second && second <= most
}

/// `Bytes.firstUtf8`: the code of the character at the front, if one is
/// well formed there, and how many bytes it or its ill-formed part takes.
fn first_utf8(list: &[u32]) -> (Option<u32>, usize) {
    let [lead, rest @ ..] = list else {
        return (None, 0);
    };
    match lead {
        0..=127 => (Some(*lead), 1),
        194..=223 => match rest {
            [second, ..] if continues(*second) => (Some((lead - 192) * 64 + (second - 128)), 2),
            _ => (None, 1),
        },
        224..=239 => match rest {
            [second, ..] if !second_of_three(*lead, *second) => (None, 1),
            [second, third, ..] if continues(*third) => (
                Some((lead - 224) * 4096 + (second - 128) * 64 + (third - 128)),
                3,
            ),
            [_, ..] => (None, 2),
            [] => (None, 1),
        },
        240..=244 => match rest {
            [second, ..] if !second_of_four(*lead, *second) => (None, 1),
            [_, third, ..] if !continues(*third) => (None, 2),
            [second, third, fourth, ..] if continues(*fourth) => (
                Some(
                    (lead - 240) * 262144
                        + (second - 128) * 4096
                        + (third - 128) * 64
                        + (fourth - 128),
                ),
                4,
            ),
            [_, _, ..] => (None, 3),
            [_] => (None, 2),
            [] => (None, 1),
        },
        _ => (None, 1),
    }
}

/// `Bytes.decodeLossy`, and `Bytes.lossyChar` for each part it finds.
fn decode_lossy(list: &[u8]) -> String {
    let numbers: Vec<u32> = list.iter().map(|b| u32::from(*b)).collect();
    let mut out = String::new();
    let mut rest = &numbers[..];
    loop {
        let (found, length) = first_utf8(rest);
        if length == 0 {
            return out;
        }
        out.push(found.and_then(char::from_u32).unwrap_or('\u{FFFD}'));
        rest = &rest[length..];
    }
}

/// `Crypto.Sha256.roundConstants`.
const ROUND_CONSTANTS: [u32; 64] = [
    1116352408, 1899447441, 3049323471, 3921009573, 961987163, 1508970993, 2453635748, 2870763221,
    3624381080, 310598401, 607225278, 1426881987, 1925078388, 2162078206, 2614888103, 3248222580,
    3835390401, 4022224774, 264347078, 604807628, 770255983, 1249150122, 1555081692, 1996064986,
    2554220882, 2821834349, 2952996808, 3210313671, 3336571891, 3584528711, 113926993, 338241895,
    666307205, 773529912, 1294757372, 1396182291, 1695183700, 1986661051, 2177026350, 2456956037,
    2730485921, 2820302411, 3259730800, 3345764771, 3516065817, 3600352804, 4094571909, 275423344,
    430227734, 506948616, 659060556, 883997877, 958139571, 1322822218, 1537002063, 1747873779,
    1955562222, 2024104815, 2227730452, 2361852424, 2428436474, 2756734187, 3204031479, 3329325298,
];

/// `Crypto.Sha256.Chain.initial`, the words `a` to `h`.
const INITIAL: [u32; 8] = [
    1779033703, 3144134277, 1013904242, 2773480762, 1359893119, 2600822924, 528734635, 1541459225,
];

/// A sum as a 32-bit word (`Crypto.Sha256.wrap`).
fn sum(words: &[u32]) -> u32 {
    words.iter().fold(0, |a, b| a.wrapping_add(*b))
}

/// `Crypto.Sha256.asDefined`. The definition's words are `Nat`s below 2^32,
/// so `u32`s here.
fn sha256(message: &[u8]) -> Vec<u8> {
    // `Crypto.Sha256.pad`.
    let mut padded = message.to_vec();
    padded.push(128);
    padded.extend(vec![0; (119 - message.len() % 64) % 64]);
    let bits = message.len() as u64 * 8;
    padded.extend((0..8).rev().map(|i| (bits >> (8 * i)) as u8));

    let mut chain = INITIAL;
    for block in padded.as_chunks::<64>().0 {
        chain = one_block(chain, block);
    }
    chain
        .iter()
        .flat_map(|word| (0..4).rev().map(move |i| (word >> (8 * i)) as u8))
        .collect()
}

/// `Crypto.Sha256.Chain.block`: the schedule is oldest first here, where
/// `Crypto.Sha256.extend` keeps it newest first.
fn one_block(chain: [u32; 8], block: &[u8; 64]) -> [u32; 8] {
    let mut schedule: Vec<u32> = block
        .as_chunks::<4>()
        .0
        .iter()
        .map(|b| b.iter().fold(0, |word, b| word * 256 + u32::from(*b)))
        .collect();
    for t in 16..64 {
        let (w2, w7, w15, w16) = (
            schedule[t - 2],
            schedule[t - 7],
            schedule[t - 15],
            schedule[t - 16],
        );
        let small0 = w15.rotate_right(7) ^ w15.rotate_right(18) ^ (w15 >> 3);
        let small1 = w2.rotate_right(17) ^ w2.rotate_right(19) ^ (w2 >> 10);
        schedule.push(sum(&[small1, w7, small0, w16]));
    }
    let [mut a, mut b, mut c, mut d, mut e, mut f, mut g, mut h] = chain;
    for (constant, word) in ROUND_CONSTANTS.iter().zip(schedule) {
        let big1 = e.rotate_right(6) ^ e.rotate_right(11) ^ e.rotate_right(25);
        let choose = (e & f) ^ (!e & g);
        let t1 = sum(&[h, big1, choose, *constant, word]);
        let big0 = a.rotate_right(2) ^ a.rotate_right(13) ^ a.rotate_right(22);
        let majority = (a & b) ^ (a & c) ^ (b & c);
        let t2 = sum(&[big0, majority]);
        (a, b, c, d, e, f, g, h) = (sum(&[t1, t2]), a, b, c, sum(&[d, t1]), e, f, g);
    }
    let after = [a, b, c, d, e, f, g, h];
    std::array::from_fn(|i| sum(&[chain[i], after[i]]))
}

/// `Crypto.Hmac.over Crypto.sha256`.
fn hmac_sha256(key: &[u8], message: &[u8]) -> Vec<u8> {
    let mut block = if key.len() <= 64 {
        key.to_vec()
    } else {
        sha256(key)
    };
    block.resize(64, 0);
    let padded = |pad: u8| block.iter().map(|b| b ^ pad).collect::<Vec<u8>>();
    let inner = sha256(&[&padded(54), message].concat());
    sha256(&[padded(92), inner].concat())
}

/// `Crypto.Pbkdf2.firstBlock Crypto.hmacSha256`: a count of 0 is taken as 1.
fn pbkdf2_hmac_sha256(password: &[u8], salt: &[u8], iterations: usize) -> Vec<u8> {
    let first = hmac_sha256(password, &[salt, &[0, 0, 0, 1]].concat());
    let (mut previous, mut sum) = (first.clone(), first);
    for _ in 1..iterations {
        previous = hmac_sha256(password, &previous);
        sum = xor(&sum, &previous);
    }
    sum
}

/// `Crypto.xor`: as long as the shorter (`List.zipWith`).
fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(a, b)| a ^ b).collect()
}

/// The edges the library's own tests may not reach, each answer worked out
/// by hand from the definition; the digests are the standards' own examples
/// (FIPS 180-4's "abc" and empty message; RFC 4231's cases 2 and 6, a key
/// over a block long; RFC 7914 §11's PBKDF2).
#[test]
fn bytes_as_the_library_defines_them() {
    let b = |list: &[u8]| bytes(list.to_vec());
    let n = |n: u32| V::Nat(BigUint::from(n));
    let huge = || V::Nat(BigUint::from(1u32) << 70);
    let run = |op, args: &[V]| format!("{:?}", native(op, args).unwrap());
    let is = |op, args: &[V], expected: V| {
        assert_eq!(run(op, args), format!("{expected:?}"), "{op:?} {args:?}");
    };
    let hex = |list: &[u8]| -> String { list.iter().map(|b| format!("{b:02x}")).collect() };
    use BytesNative::*;

    let abc = || b(&[1, 2, 3]);
    is(Get, &[abc(), n(2)], some(n(3)));
    is(Get, &[abc(), n(3)], none());
    is(Get, &[abc(), huge()], none());
    is(Take, &[abc(), huge()], abc());
    is(Drop, &[abc(), huge()], b(&[]));
    is(Slice, &[abc(), n(1), n(2)], b(&[2]));
    is(Slice, &[abc(), n(2), n(1)], b(&[]));
    is(Slice, &[abc(), n(1), huge()], b(&[2, 3]));
    is(Slice, &[abc(), huge(), huge()], b(&[]));
    is(Uncons, &[b(&[])], none());
    is(Uncons, &[abc()], some(pair(n(1), b(&[2, 3]))));
    is(Concat, &[list(vec![])], b(&[]));
    is(
        Concat,
        &[list(vec![abc(), b(&[]), b(&[4])])],
        b(&[1, 2, 3, 4]),
    );
    is(StartsWith, &[b(&[]), b(&[])], boolean(true));
    is(StartsWith, &[b(&[1]), abc()], boolean(false));
    is(Find, &[abc(), n(0), b(&[2, 3])], some(n(1)));
    is(Find, &[abc(), n(2), b(&[2, 3])], none());
    is(Find, &[abc(), n(3), b(&[])], some(n(3)));
    is(Find, &[abc(), n(4), b(&[])], none());
    is(Find, &[abc(), huge(), b(&[])], none());
    is(Xor, &[abc(), b(&[255])], b(&[254]));
    assert!(native(FromList, &[list(vec![n(256)])]).is_err());
    is(FromList, &[list(vec![n(255)])], b(&[255]));
    is(ToList, &[b(&[0, 255])], list(vec![n(0), n(255)]));

    // Every length of character round-trips; strictly, an overlong form, a
    // surrogate, a code above U+10FFFF and a character cut short don't read.
    let text = "aé€😀\u{10FFFF}";
    let encoded = native(Utf8, &[V::Text(text.into())]).unwrap();
    let V::Bytes(list_of) = &encoded else {
        panic!("{encoded:?}")
    };
    assert_eq!(**list_of, *text.as_bytes());
    is(
        ToText,
        std::slice::from_ref(&encoded),
        some(V::Text(text.into())),
    );
    is(ToTextLossy, &[encoded], V::Text(text.into()));
    for (ill, lossy) in [
        (&[0xC0, 0x80][..], "\u{FFFD}\u{FFFD}"),
        (&[0xE0, 0x80, 0x80], "\u{FFFD}\u{FFFD}\u{FFFD}"),
        (&[0xED, 0xA0, 0x80], "\u{FFFD}\u{FFFD}\u{FFFD}"),
        (
            &[0xF4, 0x90, 0x80, 0x80],
            "\u{FFFD}\u{FFFD}\u{FFFD}\u{FFFD}",
        ),
        (&[0xF0, 0x9F, 0x98], "\u{FFFD}"),
        (&[0xE2, 0x82, 0x61], "\u{FFFD}a"),
        (&[0x80, 0x61], "\u{FFFD}a"),
    ] {
        is(ToText, &[b(ill)], none());
        is(ToTextLossy, &[b(ill)], V::Text(lossy.into()));
    }

    assert_eq!(
        hex(&sha256(b"abc")),
        "ba7816bf8f01cfea414140de5dae2223b00361a396177a9cb410ff61f20015ad"
    );
    assert_eq!(
        hex(&sha256(b"")),
        "e3b0c44298fc1c149afbf4c8996fb92427ae41e4649b934ca495991b7852b855"
    );
    assert_eq!(
        hex(&hmac_sha256(b"Jefe", b"what do ya want for nothing?")),
        "5bdcc146bf60754e6a042426089575c75a003f089d2739839dec58b964ec3843"
    );
    assert_eq!(
        hex(&hmac_sha256(
            &[0xAA; 131],
            b"Test Using Larger Than Block-Size Key - Hash Key First"
        )),
        "60e431591ee0b67f0d8a26aacbf5b77f8e0bc6213728c5140546040f0ee37f54"
    );
    assert_eq!(
        hex(&pbkdf2_hmac_sha256(b"passwd", b"salt", 1)),
        "55ac046e56e3089fec1691c22544b605f94185216dde0465e68b9d57c20dacbc"
    );
    assert_eq!(
        hex(&pbkdf2_hmac_sha256(b"Password", b"NaCl", 80000)),
        "4ddcd8f60b98be21830cee5ef22701f9641a4418d04c0414aeff08876b34ab56"
    );
    assert_eq!(
        pbkdf2_hmac_sha256(b"passwd", b"salt", 0),
        pbkdf2_hmac_sha256(b"passwd", b"salt", 1)
    );
}
