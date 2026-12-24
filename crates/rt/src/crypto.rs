//! SHA-256, HMAC-SHA-256, PBKDF2 and a comparison in constant time: the
//! library code that runs in place of `Crypto.sha256`, `Crypto.hmacSha256`,
//! `Crypto.pbkdf2HmacSha256`, `Crypto.sameBytes` and `Crypto.xor`
//! (std/Crypto/Crypto.sw) when a program runs.
//!
//! **What is trusted here.** The crates `sha2` (FIPS 180-4), `hmac` (RFC
//! 2104) and `subtle` (the comparison), with what they depend on
//! (`digest`, `crypto-common`, `block-buffer`, `hybrid-array`, `typenum`,
//! `ctutils`, `cmov`, `cpufeatures`, `cfg-if`; docs/trusted-crypto.md has
//! the versions and licences), and the functions of this file, which only
//! pass bytes to them, loop and exclusive-or. Each must give exactly what the definition
//! it replaces gives: that is tested (`crates/cli/tests/running/crypto.rs`,
//! on every runner, on the standards' vectors, every length across the
//! block boundaries and random inputs), not proved. The kernel never calls
//! this code: a proof computes with the definitions.
//!
//! What the definitions can't say and this code adds: [`same_bytes`] takes
//! time that depends on the lengths only, as far as `subtle` manages (it
//! calls itself a best effort), and none of these branches on a byte of its
//! input.

use hmac::{Hmac, KeyInit, Mac};
use sha2::{Digest, Sha256};

use crate::value::Value;

/// The SHA-256 digest.
pub fn sha256(message: &[u8]) -> [u8; 32] {
    Sha256::digest(message).into()
}

/// HMAC-SHA-256 of `message` under `key`, of any length.
pub fn hmac_sha256(key: &[u8], message: &[u8]) -> [u8; 32] {
    keyed(key)
        .chain_update(message)
        .finalize()
        .into_bytes()
        .into()
}

/// HMAC-SHA-256 keyed with `key`: RFC 2104 takes a key of any length, so
/// this can't fail.
fn keyed(key: &[u8]) -> Hmac<Sha256> {
    <Hmac<Sha256> as KeyInit>::new_from_slice(key).expect("HMAC takes a key of any length")
}

/// PBKDF2 with HMAC-SHA-256 and one block of output (RFC 8018 §5.2 with
/// `dkLen = hLen`; RFC 5802's `Hi`): `U_1 = HMAC(password, salt ‖ 0 0 0 1)`,
/// `U_k = HMAC(password, U_{k-1})`, and the exclusive or of the first
/// `iterations` of them. As the definition has it, no iterations count as
/// one.
pub fn pbkdf2_hmac_sha256(password: &[u8], salt: &[u8], iterations: u64) -> [u8; 32] {
    let keyed = keyed(password);
    let mut block: [u8; 32] = keyed
        .clone()
        .chain_update(salt)
        .chain_update([0, 0, 0, 1])
        .finalize()
        .into_bytes()
        .into();
    let mut sum = block;
    for _ in 1..iterations {
        block = keyed
            .clone()
            .chain_update(block)
            .finalize()
            .into_bytes()
            .into();
        for (s, b) in sum.iter_mut().zip(block) {
            *s ^= b;
        }
    }
    sum
}

/// Whether the two are the same bytes, in time that depends on their
/// lengths and not on where they differ. Different lengths answer at once:
/// a length isn't secret.
pub fn same_bytes(a: &[u8], b: &[u8]) -> bool {
    use subtle::ConstantTimeEq;
    a.ct_eq(b).into()
}

/// The exclusive or of the two, byte by byte, as long as the shorter.
pub fn xor(a: &[u8], b: &[u8]) -> Vec<u8> {
    a.iter().zip(b).map(|(a, b)| a ^ b).collect()
}

/// An iteration count: a number too big for a `u64` is more rounds than any
/// run finishes, and more steps than any limit.
pub fn iterations(count: &Value) -> u64 {
    match count {
        Value::Nat(n) => *n,
        _ => u64::MAX,
    }
}

/// What a run is charged for a PBKDF2 of `count` iterations, in steps:
/// [`STEPS_A_ROUND`] each, so that a step limit stops a long one about
/// when it would stop other work that takes as long.
pub fn steps(count: &Value) -> u64 {
    iterations(count).saturating_mul(STEPS_A_ROUND)
}

/// Steps charged for one PBKDF2 iteration (two SHA-256 blocks, about
/// 0.7 µs with the processor's SHA instructions): an estimate of the steps
/// the machine takes in that time, not a measurement, and far fewer than
/// the definition as written takes.
pub const STEPS_A_ROUND: u64 = 100;

#[cfg(test)]
mod tests {
    use super::*;

    // The digests are written in two halves: a whole 64-digit literal in
    // this crate's source is taken for a pinned content hash
    // (`pinned_hashes`).
    fn hex(bytes: &[u8]) -> String {
        bytes.iter().map(|b| format!("{b:02x}")).collect()
    }

    /// FIPS 180-4's one-block example.
    #[test]
    fn sha256_of_abc() {
        assert_eq!(
            hex(&sha256(b"abc")),
            concat!(
                "ba7816bf8f01cfea414140de5dae2223",
                "b00361a396177a9cb410ff61f20015ad"
            )
        );
    }

    /// RFC 4231, test case 2.
    #[test]
    fn hmac_of_the_rfc_s_second_case() {
        assert_eq!(
            hex(&hmac_sha256(b"Jefe", b"what do ya want for nothing?")),
            concat!(
                "5bdcc146bf60754e6a042426089575c7",
                "5a003f089d2739839dec58b964ec3843"
            )
        );
    }

    /// RFC 7914 §11's vectors, of which one block is the first 32 bytes; no
    /// rounds count as one.
    #[test]
    fn pbkdf2_of_the_rfc_s_vectors() {
        let one = concat!(
            "55ac046e56e3089fec1691c22544b605",
            "f94185216dde0465e68b9d57c20dacbc"
        );
        assert_eq!(hex(&pbkdf2_hmac_sha256(b"passwd", b"salt", 1)), one);
        assert_eq!(hex(&pbkdf2_hmac_sha256(b"passwd", b"salt", 0)), one);
        assert_eq!(
            hex(&pbkdf2_hmac_sha256(b"Password", b"NaCl", 80000)),
            concat!(
                "4ddcd8f60b98be21830cee5ef22701f9",
                "641a4418d04c0414aeff08876b34ab56"
            )
        );
    }

    #[test]
    fn xor_stops_at_the_shorter() {
        assert_eq!(xor(&[1, 2, 3], &[3, 3]), [2, 1]);
        assert_eq!(xor(&[], &[3, 3]), [0u8; 0]);
    }

    #[test]
    fn same_bytes_is_equality() {
        assert!(same_bytes(b"", b""));
        assert!(same_bytes(b"abc", b"abc"));
        assert!(!same_bytes(b"abc", b"abd"));
        assert!(!same_bytes(b"abc", b"ab"));
    }
}
