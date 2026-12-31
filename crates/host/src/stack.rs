//! A thread on a stack this module maps (stage NO7 of
//! docs/proposals/native-only.md).
//!
//! A native run's stack is sized for its frame limit: 9.1 GB for the
//! roguelike, up to the 64 GiB cap (D1299), of which a run touches only what
//! it recurses into. The thread library maps a thread's stack as ordinary
//! private memory, which Linux charges against its commit limit: under the
//! default heuristic (`vm.overcommit_memory` 0) a single mapping bigger than
//! RAM plus swap is refused, so `run --native`'s 64 GiB failed on a 16 GB
//! machine, and a built executable's 9.1 GB would on a small one. Mapped
//! here with `MAP_NORESERVE`, the stack is address space only under the
//! heuristic and under "always" (mode 1). Under strict accounting (mode 2)
//! Linux ignores `MAP_NORESERVE` and a stack past the commit limit is
//! refused, which the caller reports before anything runs. macOS reserves
//! address space lazily either way, and takes the same path.
//!
//! The [`GUARD`] bytes below the stack are inaccessible, as the thread library's
//! guard page is: a Rust function that overflowed the stack would fault
//! there, not write past it. Native code stops well above it (the frame
//! counter, then the stack-pointer check).
//!
//! A fault in that guard area is a pass that recursed with no depth guard.
//! Rust's own handler for it knows only the stacks of threads Rust started,
//! and the thread has no alternate signal stack of its own, so the kernel
//! can't deliver the fault on the overflowed stack: macOS ends the process
//! with `SIGILL`, Linux with `SIGSEGV`, and nothing is printed (SW-5126).
//! So below the guard is an alternate signal stack, and a handler installed
//! for `SIGSEGV` and `SIGBUS` prints [`OUT_OF_STACK_MESSAGE`] and exits with
//! [`OUT_OF_STACK`] for a fault in a guard area mapped here, and leaves any
//! other fault to the handler before it. Either way the process ends, so it
//! first leaves keys mode if a program is in it, or the shell after it would
//! get a terminal that shows nothing typed (SW-5129). The mapping, from low
//! addresses:
//!
//! ```text
//! [ page, inaccessible ][ SIGNAL_STACK ][ GUARD, inaccessible ][ stack ]
//! ```

use std::ffi::c_void;
use std::io;
use std::panic::{AssertUnwindSafe, catch_unwind, resume_unwind};
use std::ptr;
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::{Once, OnceLock};

/// The inaccessible bytes below the stack (rounded up to whole pages).
pub const GUARD: usize = 64 * 1024;

/// The alternate signal stack's bytes, below the guard: room for the kernel's
/// signal frame (macOS's `MINSIGSTKSZ` is 32 KiB) and the handler's few
/// frames.
const SIGNAL_STACK: usize = 128 * 1024;

/// The exit status when a thread on a stack mapped here runs out of it: the
/// next after the CLI's 0 to 3 (3 is "did not finish"), and unlike Rust's
/// 101 for a panic and the 70 to 73 of `run --js`'s worker.
pub const OUT_OF_STACK: i32 = 4;

/// What is printed on standard error before exiting with [`OUT_OF_STACK`].
pub const OUT_OF_STACK_MESSAGE: &str = "error: Stitchwort ran out of stack (an internal error: a pass with no depth guard); please report it\n";

/// The lowest addresses of the guard areas of the threads running on stacks
/// mapped here; 0 is a free slot. Each area is `guard_len()` bytes. Fixed
/// and lock-free, as the fault handler reads it. A thread that finds no free
/// slot runs unregistered, and overflows as it would without this module.
static GUARDS: [AtomicUsize; 64] = [const { AtomicUsize::new(0) }; 64];

/// The length of every guard area: `GUARD` rounded up to whole pages, set
/// once before any area is registered.
static GUARD_LEN: AtomicUsize = AtomicUsize::new(0);

/// The `SIGSEGV` and `SIGBUS` actions in place before [`on_fault`] was
/// installed, set before it is.
static PREVIOUS: OnceLock<[libc::sigaction; 2]> = OnceLock::new();

/// Installs [`on_fault`] for `SIGSEGV` and `SIGBUS`, once per process.
static INSTALL: Once = Once::new();

/// The handler for `SIGSEGV` and `SIGBUS`, run on the alternate signal stack.
///
/// It is async-signal-safe: it reads atomics (lock-free loads), a
/// `OnceLock` set before the handler was installed and never changed (an
/// acquire load, then plain reads), and a static string, and calls only
/// `write`, `tcsetattr`, `_exit` and `sigaction`, which POSIX lists as safe in
/// a handler ([`crate::terminal::undo_in_fault`]).
/// It allocates nothing, takes no lock, formats nothing and can't panic.
extern "C" fn on_fault(signal: libc::c_int, info: *mut libc::siginfo_t, _context: *mut c_void) {
    // SAFETY: the kernel passes a valid `siginfo_t` to an `SA_SIGINFO`
    // handler; `si_addr` is the faulting address for these two signals.
    #[allow(unsafe_code)]
    let address = unsafe { (*info).si_addr() } as usize;
    let len = GUARD_LEN.load(Ordering::Relaxed);
    let in_guard = GUARDS.iter().any(|slot| {
        let start = slot.load(Ordering::Relaxed);
        start != 0 && address.wrapping_sub(start) < len
    });
    // Before the message, so that it stays on the screen the user is left with.
    crate::terminal::undo_in_fault();
    #[allow(unsafe_code)]
    if in_guard {
        let message = OUT_OF_STACK_MESSAGE.as_bytes();
        // SAFETY: writes a static buffer, then ends the process at once,
        // without running anything else of this one.
        unsafe {
            libc::write(2, message.as_ptr().cast::<c_void>(), message.len());
            libc::_exit(OUT_OF_STACK);
        }
    }
    // Not an overflow of a stack mapped here: put back the handler before
    // this one and return, so the faulting instruction runs again and faults
    // to it. Rust's reports an overflow of a thread it started, and any other
    // fault ends the process as it would have.
    let previous = PREVIOUS.get().map(|actions| {
        if signal == libc::SIGBUS {
            &actions[1]
        } else {
            &actions[0]
        }
    });
    // SAFETY: an action read from the kernel before, or the default one.
    #[allow(unsafe_code)]
    unsafe {
        match previous {
            Some(action) => {
                libc::sigaction(signal, action, ptr::null_mut());
            }
            None => {
                libc::signal(signal, libc::SIG_DFL);
            }
        }
    }
}

/// Installs [`on_fault`], with the previous actions saved first.
#[allow(unsafe_code)]
fn install_handler(guard: usize) {
    INSTALL.call_once(|| {
        GUARD_LEN.store(guard, Ordering::Relaxed);
        // SAFETY: `sigaction` with a null new action only reads the current
        // one; the new action is fully initialised (zeroed, then the
        // handler, flags and an empty mask set).
        unsafe {
            let mut previous: [libc::sigaction; 2] = std::mem::zeroed();
            for (signal, saved) in [libc::SIGSEGV, libc::SIGBUS].into_iter().zip(&mut previous) {
                if libc::sigaction(signal, ptr::null(), saved) != 0 {
                    return;
                }
            }
            if PREVIOUS.set(previous).is_err() {
                return;
            }
            let mut action: libc::sigaction = std::mem::zeroed();
            let handler: extern "C" fn(libc::c_int, *mut libc::siginfo_t, *mut c_void) = on_fault;
            action.sa_sigaction = handler as libc::sighandler_t;
            action.sa_flags = libc::SA_SIGINFO | libc::SA_ONSTACK;
            libc::sigemptyset(&mut action.sa_mask);
            for signal in [libc::SIGSEGV, libc::SIGBUS] {
                libc::sigaction(signal, &action, ptr::null_mut());
            }
        }
    });
}

/// A guard area's slot in [`GUARDS`], freed when dropped.
struct Registered(Option<&'static AtomicUsize>);

impl Registered {
    fn new(start: usize) -> Self {
        Self(GUARDS.iter().find(|slot| {
            slot.compare_exchange(0, start, Ordering::Relaxed, Ordering::Relaxed)
                .is_ok()
        }))
    }
}

impl Drop for Registered {
    fn drop(&mut self) {
        if let Some(slot) = self.0 {
            slot.store(0, Ordering::Relaxed);
        }
    }
}

// POSIX, in glibc and in macOS's libSystem; the `libc` crate binds it for
// Linux only.
#[allow(unsafe_code)]
unsafe extern "C" {
    fn pthread_attr_setstack(
        attr: *mut libc::pthread_attr_t,
        stackaddr: *mut c_void,
        stacksize: libc::size_t,
    ) -> libc::c_int;
}

/// A closure and, once the thread has run it, what it returned or how it
/// panicked.
struct Job<F, T> {
    f: Option<F>,
    result: Option<std::thread::Result<T>>,
    /// The lowest address of the thread's alternate signal stack, which is
    /// `SIGNAL_STACK` bytes.
    signal_stack: *mut c_void,
}

/// The new thread's start: sets its alternate signal stack and runs the
/// job's closure, catching a panic so it can be raised again in the caller,
/// as `std::thread`'s join does.
extern "C" fn start<F: FnOnce() -> T, T>(job: *mut c_void) -> *mut c_void {
    // SAFETY: `job` is the `Job` `run_on` made, which outlives this thread
    // (it joins before returning) and which nothing else touches meanwhile.
    #[allow(unsafe_code)]
    let job = unsafe { &mut *job.cast::<Job<F, T>>() };
    let mut signal_stack = libc::stack_t {
        ss_sp: job.signal_stack,
        ss_size: SIGNAL_STACK,
        ss_flags: 0,
    };
    // SAFETY: the signal stack is part of the thread's mapping, which
    // outlives it, and is disabled again before the thread ends. If the call
    // fails, a fault in the guard area ends the process with no message.
    #[allow(unsafe_code)]
    unsafe {
        libc::sigaltstack(&signal_stack, ptr::null_mut());
    }
    if let Some(f) = job.f.take() {
        job.result = Some(catch_unwind(AssertUnwindSafe(f)));
    }
    signal_stack.ss_flags = libc::SS_DISABLE;
    // SAFETY: as above.
    #[allow(unsafe_code)]
    unsafe {
        libc::sigaltstack(&signal_stack, ptr::null_mut());
    }
    ptr::null_mut()
}

/// An `mmap`ped region, unmapped when dropped.
struct Mapping {
    base: *mut c_void,
    len: usize,
}

impl Drop for Mapping {
    fn drop(&mut self) {
        // SAFETY: `base` and `len` are a mapping `run_on` made, whose
        // thread has ended.
        #[allow(unsafe_code)]
        unsafe {
            libc::munmap(self.base, self.len);
        }
    }
}

/// The error for a pthread function's nonzero result.
fn check(code: i32) -> io::Result<()> {
    if code == 0 {
        Ok(())
    } else {
        Err(io::Error::from_raw_os_error(code))
    }
}

/// Runs `f` on a new thread whose stack is `stack` bytes (rounded up to
/// whole pages) mapped here, and returns what it returned; a panic in `f`
/// is raised again here. An error, with nothing run, if the stack can't be
/// mapped or the thread can't be started.
#[allow(unsafe_code)]
pub fn run_on<T: Send, F: FnOnce() -> T + Send>(stack: usize, f: F) -> io::Result<T> {
    // SAFETY: `sysconf` has no preconditions.
    let page = usize::try_from(unsafe { libc::sysconf(libc::_SC_PAGESIZE) })
        .ok()
        .filter(|&page| page > 0)
        .unwrap_or(4096);
    let round = |n: usize| n.checked_next_multiple_of(page);
    let too_big = || io::Error::new(io::ErrorKind::InvalidInput, "the stack is too big");
    let size = round(stack.max(page)).ok_or_else(too_big)?;
    let guard = round(GUARD).ok_or_else(too_big)?;
    let signal = round(SIGNAL_STACK).ok_or_else(too_big)?;
    // Below the guard area: an inaccessible page, then the signal stack.
    let below = page + signal;
    let len = (size.checked_add(guard))
        .and_then(|len| len.checked_add(below))
        .ok_or_else(too_big)?;

    #[cfg(any(target_os = "linux", target_os = "android"))]
    let flags = libc::MAP_PRIVATE | libc::MAP_ANONYMOUS | libc::MAP_NORESERVE | libc::MAP_STACK;
    #[cfg(not(any(target_os = "linux", target_os = "android")))]
    let flags = libc::MAP_PRIVATE | libc::MAP_ANON | libc::MAP_NORESERVE;
    // SAFETY: a fresh anonymous mapping, at an address the kernel picks.
    let base = unsafe {
        libc::mmap(
            ptr::null_mut(),
            len,
            libc::PROT_READ | libc::PROT_WRITE,
            flags,
            -1,
            0,
        )
    };
    if base == libc::MAP_FAILED {
        return Err(io::Error::last_os_error());
    }
    let mapping = Mapping { base, len };
    // SAFETY: offsets within the mapping just made.
    let (signal_stack, guard_start, stack_start) = unsafe {
        let bytes = base.cast::<u8>();
        (bytes.add(page), bytes.add(below), bytes.add(below + guard))
    };
    // SAFETY: the first page and the `guard` bytes above the signal stack,
    // both in the mapping just made.
    if unsafe { libc::mprotect(base, page, libc::PROT_NONE) } != 0
        || unsafe { libc::mprotect(guard_start.cast::<c_void>(), guard, libc::PROT_NONE) } != 0
    {
        return Err(io::Error::last_os_error());
    }
    install_handler(guard);
    // Before the thread starts, so the handler on it sees the area; freed
    // after the join, before the mapping is.
    let registered = Registered::new(guard_start as usize);

    let mut job = Job {
        f: Some(f),
        result: None,
        signal_stack: signal_stack.cast::<c_void>(),
    };
    // SAFETY: the attributes are initialised before use and destroyed
    // after; the stack is the mapping above the guard, page-aligned and a
    // whole number of pages, which outlives the thread (joined below, before
    // `mapping` is dropped); `job` outlives the thread too, and this thread
    // doesn't touch it until the join. `F` and `T` are `Send`, so running
    // the closure and returning its result on the other thread is sound, as
    // in `std::thread::scope`.
    unsafe {
        let mut attr: libc::pthread_attr_t = std::mem::zeroed();
        check(libc::pthread_attr_init(&mut attr))?;
        let started = check(pthread_attr_setstack(
            &mut attr,
            stack_start.cast::<c_void>(),
            size,
        ))
        .and_then(|()| {
            let mut thread: libc::pthread_t = std::mem::zeroed();
            check(libc::pthread_create(
                &mut thread,
                &attr,
                start::<F, T>,
                (&raw mut job).cast::<c_void>(),
            ))
            .map(|()| thread)
        });
        libc::pthread_attr_destroy(&mut attr);
        let thread = started?;
        // A thread that can't be joined would leave `job` and the stack in
        // use: give up rather than free them.
        if libc::pthread_join(thread, ptr::null_mut()) != 0 {
            std::process::abort();
        }
    }
    drop(registered);
    drop(mapping);
    match job.result {
        Some(Ok(value)) => Ok(value),
        Some(Err(panic)) => resume_unwind(panic),
        None => unreachable!("the thread ran its job"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn the_closure_runs_on_the_stack_given() {
        let outside = 0u8;
        let outside = &raw const outside as usize;
        let (inside, answer) = run_on(1024 * 1024, || {
            let marker = 0u8;
            (std::hint::black_box(&raw const marker) as usize, 42)
        })
        .expect("a thread");
        assert_eq!(answer, 42);
        assert!(inside.abs_diff(outside) > 1024 * 1024, "the caller's stack");
    }

    #[test]
    fn it_borrows_from_the_caller() {
        let mut seen = Vec::new();
        run_on(1024 * 1024, || seen.push(1)).expect("a thread");
        assert_eq!(seen, [1]);
    }

    #[test]
    fn a_deep_recursion_uses_the_whole_stack() {
        fn depth(n: u64) -> u64 {
            let pad = std::hint::black_box([n; 64]);
            if n == 0 {
                0
            } else {
                1 + depth(n - 1) + pad[0] - n
            }
        }
        // 512 bytes or more a frame, 100,000 frames: over 50 MB.
        let stack = 256 * 1024 * 1024;
        assert_eq!(run_on(stack, || depth(100_000)).expect("a thread"), 100_000);
    }

    #[test]
    fn a_panic_is_raised_in_the_caller() {
        let caught = std::panic::catch_unwind(|| {
            run_on(1024 * 1024, || panic!("inside")).expect("a thread");
        });
        let message = caught.expect_err("the panic");
        assert_eq!(message.downcast_ref::<&str>(), Some(&"inside"));
    }

    /// The cap on a native run's stack is address space: mapping it costs
    /// no memory, under Linux's default overcommit heuristic too.
    #[cfg(target_pointer_width = "64")]
    #[test]
    fn the_cap_is_reserved_without_memory() {
        let cap = crate::NATIVE_STACK;
        assert_eq!(run_on(cap, || 7).expect("64 GiB of address space"), 7);
    }
}
