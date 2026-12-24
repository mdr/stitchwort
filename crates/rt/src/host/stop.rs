//! A clean stop (docs/proposals/running-a-service.md §3.2): what the
//! program's `stop.heed` leaves for whoever catches the signals that would
//! end the run.
//!
//! A program that heeds has a pipe ([`super::net::Net`]'s stop pipe) which
//! its waits watch. The first signal writes a byte to it ([`ask`]) instead
//! of ending the program: `net.accept` answers `Stopping` from then on, the
//! program finishes what it has in hand and returns. The catcher gives it
//! the time limit it asked for, and ends it as a signal always has if that
//! passes or a second signal comes. A program that never heeds is ended at
//! once, as before.

use std::io::{PipeWriter, Write};
use std::sync::{Mutex, MutexGuard, PoisonError};
use std::time::{Duration, Instant};

/// The program that heeds, if one does: where to write, and how long it
/// then has.
static HEEDED: Mutex<Option<(PipeWriter, Duration)>> = Mutex::new(None);

fn heeded() -> MutexGuard<'static, Option<(PipeWriter, Duration)>> {
    HEEDED.lock().unwrap_or_else(PoisonError::into_inner)
}

/// When the program that has been asked to stop must be done: the limit it
/// asked for, measured from when the signal came.
static DUE: Mutex<Option<Instant>> = Mutex::new(None);

/// When the program must be done, if it has been asked to stop: the limit
/// it gave [`heed`], from the moment of [`ask`]. The catcher ends it a
/// [`MARGIN`] later. A program that finds its stop pipe written to finds
/// this set. `None` before that; and for a limit past what the clock can
/// count, which no wait needs cutting for.
pub fn due() -> Option<Instant> {
    *DUE.lock().unwrap_or_else(PoisonError::into_inner)
}

fn set_due(due: Option<Instant>) {
    *DUE.lock().unwrap_or_else(PoisonError::into_inner) = due;
}

/// What the program says it is in the middle of (`stop.doing`), for the
/// line written if it is ended at its limit. The program's own words.
static DOING: Mutex<Option<String>> = Mutex::new(None);

/// The program is now doing `what`, or with `None` nothing it has named.
pub fn doing(what: Option<String>) {
    *DOING.lock().unwrap_or_else(PoisonError::into_inner) = what;
}

/// What the program last said it was doing, if it hasn't finished it: one
/// line, with anything that would start another left out (the control
/// characters, and the line and paragraph separators U+2028 and U+2029).
/// Marks that change the direction of text are the library's to write out
/// before it says what it is doing (`Http.Serve.doing`), by the rule its
/// other lines use. For the thread that ends a program at its limit, not for a signal
/// handler: it takes a lock.
pub fn still_doing() -> Option<String> {
    let doing = DOING.lock().unwrap_or_else(PoisonError::into_inner);
    doing.as_ref().map(|what| {
        what.chars()
            .filter(|c| !c.is_control() && !matches!(c, '\u{2028}' | '\u{2029}'))
            .collect()
    })
}

/// How long after the limit a program asked for it is ended. The library
/// plans its stop to the limit itself (`Http.Serve.stopEnd`): a request
/// answered at the last moment, or a `net.send` given up on at the limit,
/// is followed by the service's last line, `main` returning and the
/// process freeing what it holds. Without this the catcher and the program
/// race there, and a stop that was clean can end with the signal's status
/// in place of the program's own. That end takes 0.2 to 0.45 s under
/// `stitchwort run` on a machine with twice as much to do as it has cores;
/// and the usual 8 seconds and this are under the 10 of `docker stop`.
pub const MARGIN: Duration = Duration::from_secs(1);

/// When to end a program that was asked to stop and given `limit`: that
/// long from the asking, and [`MARGIN`] more.
pub fn end_after(limit: Duration) -> Duration {
    limit.saturating_add(MARGIN)
}

/// From now on the first signal asks the program to stop: a byte goes to
/// `wake`, and the program has `limit` to end. The latest call is the one
/// that counts.
pub fn heed(wake: PipeWriter, limit: Duration) {
    *heeded() = Some((wake, limit));
}

/// Nobody heeds any more: the program that did has ended. The registration
/// is the process's, so with two programs in one process (only tests have
/// them) the first to end forgets the other's too, and that one is then
/// ended at once by a signal.
pub fn forget() {
    *heeded() = None;
    set_due(None);
    doing(None);
}

/// A signal that would end the run has come. If a program heeds, it is
/// asked to stop, and the answer is how long to give it; that is the last
/// time it is asked, so the next signal ends the run. `None`: end the run
/// now. For a thread that waits for signals, not for a signal handler: it
/// takes a lock.
pub fn ask() -> Option<Duration> {
    let (mut wake, limit) = heeded().take()?;
    // Before the byte: whoever the byte wakes reads this.
    set_due(Instant::now().checked_add(limit));
    // A program that has just ended has closed the other end: then there
    // is nobody to wait for.
    wake.write_all(&[1]).ok()?;
    Some(limit)
}

/// Held by each test that heeds or asks: the registration is the process's.
#[cfg(test)]
pub(super) fn one_at_a_time() -> MutexGuard<'static, ()> {
    static ONE: Mutex<()> = Mutex::new(());
    ONE.lock().unwrap_or_else(PoisonError::into_inner)
}

#[cfg(test)]
mod tests {
    use std::io::Read;

    use super::*;

    /// A program that keeps to the limit it asked for is never ended at
    /// it: the catcher waits longer, by enough for `main` to return.
    #[test]
    fn the_program_is_ended_a_margin_after_its_own_limit() {
        for limit in [Duration::ZERO, Duration::from_secs(8), Duration::MAX] {
            assert!(end_after(limit) >= limit);
        }
        let limit = Duration::from_secs(8);
        assert!(end_after(limit) - limit >= Duration::from_millis(100));
        assert!(end_after(limit) - limit <= Duration::from_secs(1));
    }

    /// One test, since the registration is the process's.
    #[test]
    fn the_first_signal_asks_and_the_second_ends() {
        let _one = one_at_a_time();
        assert_eq!((ask(), due()), (None, None));
        let (mut read, write) = std::io::pipe().expect("a pipe");
        heed(write, Duration::from_secs(8));
        // The limit runs from the asking, not from when it was given.
        assert_eq!(due(), None);
        let asking = Instant::now();
        assert_eq!(ask(), Some(Duration::from_secs(8)));
        let when = due().expect("a moment to be done by");
        assert!(when >= asking + Duration::from_secs(8));
        assert!(when <= Instant::now() + Duration::from_secs(8));
        let mut byte = [0];
        read.read_exact(&mut byte).expect("the byte");
        assert_eq!(ask(), None);

        // Forgotten, or with its reader gone, nobody is asked.
        let (read, write) = std::io::pipe().expect("a pipe");
        heed(write, Duration::from_secs(8));
        forget();
        assert_eq!((ask(), due()), (None, None));
        let write = {
            let (_, write) = std::io::pipe().expect("a pipe");
            write
        };
        heed(write, Duration::from_secs(8));
        assert_eq!(ask(), None);
        drop(read);

        // What the program is doing is kept until it says otherwise or ends.
        assert_eq!(still_doing(), None);
        doing(Some(
            "GET /zones/{id: Nat}\nnot a second\u{2028} line\u{2029}".into(),
        ));
        assert_eq!(
            still_doing().as_deref(),
            Some("GET /zones/{id: Nat}not a second line")
        );
        doing(None);
        assert_eq!(still_doing(), None);
        doing(Some("GET /".into()));
        forget();
        assert_eq!(still_doing(), None);
    }
}
