//! Throwaway (SW-8629): what `super::net` needs of a secured connection,
//! with no word of the library that provides it, so that a program linked
//! without that library's one entry (`super::net::use_tls`) has none of it.

use std::time::Instant;

/// A failure: the constructor's name in the library, and words for a log.
#[derive(Debug, Clone)]
pub struct Fault {
    pub code: &'static str,
    pub why: String,
}

impl Fault {
    pub fn new(code: &'static str, why: impl Into<String>) -> Fault {
        Fault {
            code,
            why: why.into(),
        }
    }
}

pub enum Got {
    Bytes(usize),
    /// The other side said that it has sent everything.
    End,
    /// Nothing in the time allowed.
    Nothing,
}

pub trait Session: std::fmt::Debug + Send {
    fn receive(&mut self, buffer: &mut [u8], until: Instant) -> Result<Got, Fault>;
    /// Whether all of it went before `until`.
    fn send(&mut self, pieces: &[&[u8]], until: Instant) -> Result<bool, Fault>;
    fn finish(&mut self);
}
