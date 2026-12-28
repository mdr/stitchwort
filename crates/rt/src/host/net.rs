//! Sockets as host operations: the bodies of `net.listen`, `net.accept`,
//! `net.connect`, `net.receive`, `net.send`, `net.sendWatching`,
//! `net.finish`, `net.close` and `net.stopListening`
//! (docs/proposals/net.md §2, §3), which the library's `Net.real` calls.
//!
//! **Handles.** A program holds a listener or a connection as a number: a
//! slot of [`Net`]'s table in the low [`SLOT_BITS`] bits; above them, in 64
//! bits, the count of handles opened when this one was; and above that a
//! 64-bit key drawn at random for this handle alone. The count is never
//! used twice, so a number names at most one handle of its table, ever, and
//! the key makes a number from another table, one made up, or one worked
//! out from another handle's, not a handle. So a closed, foreign, invented
//! or wrong-kind number finds nothing ([`Net::find`]) and the answer is
//! `Stale`, never another connection.
//!
//! **Waiting.** Every socket is non-blocking, and all waiting is `poll`
//! with the time left: `receive` and `send` have a time limit, and `accept`
//! waits on the listener and the stop pipe together, so that asking the
//! program to stop wakes it. `send` waits on its socket and that pipe: a
//! stop doesn't end it, but it then has no longer than the stop allows
//! ([`super::stop::due`]). `sendWatching` waits for something to receive
//! as well. An interrupted wait starts again with the time
//! left.
//!
//! **Connecting.** `connect` has one time limit for all of it. The system's
//! lookup of a name has no limit of its own and can't be given one, so it
//! runs on a thread that owns nothing but the name ([`within`]): past the
//! limit the thread is left to finish and its answer is dropped; with no
//! time allowed none is started. Each address is then tried, one at a
//! time, with its share of what is left of the limit, by [`connect_one`],
//! which owns the socket until it is connected and closes it on any
//! failure: no descriptor exists here that isn't either in the table or
//! already closed. It waits on the socket and the stop pipe, and a stop is
//! to it what it is to a `send`: a request in hand may need the connection,
//! so it goes on, but no longer than the stop allows. A lookup can't watch
//! the pipe: one under way at the stop runs to the connect's own limit, and
//! the time the stop allows is looked at when it ends.
//!
//! **The end of the program.** [`Net`] is dropped with the program's
//! [`super::table::HostState`], however the run ends, and closes every
//! handle still open, newest first.
//!
//! This code is trusted and its callers are any program: no argument makes
//! it panic, and an answer is plain data that the library's wrapper checks.

use std::io::{self, IoSlice, PipeReader, PipeWriter, Read, Write};
use std::net::{IpAddr, Ipv4Addr, SocketAddr, TcpListener, TcpStream, ToSocketAddrs};
use std::os::fd::{AsRawFd, RawFd};
use std::sync::atomic::{AtomicUsize, Ordering};
use std::sync::mpsc;
use std::time::{Duration, Instant};

use num_bigint::BigInt;

use super::table::Wire;

/// The bits of a handle's number that are its slot.
const SLOT_BITS: u32 = 10;

/// The most handles (listeners and connections together) open at once.
pub const MAX_OPEN: usize = 1 << SLOT_BITS;

/// The most bytes one `net.receive` answers with.
pub const MAX_RECEIVE: usize = 64 * 1024;

/// The longest `net.receive`, `net.send` or `net.sendWatching` waits, in
/// milliseconds: a day. A longer limit is this one.
pub const MAX_WAIT_MILLIS: u64 = 24 * 60 * 60 * 1000;

/// The most lookups of a name that may be under way at once, those a
/// `net.connect` gave up on included: each is a thread until the system
/// answers it, so a program that connects again and again to a name whose
/// lookup hangs can't pile them up without end.
const MAX_LOOKUPS: usize = 32;

/// How many lookups are under way, in the whole process.
static LOOKUPS: AtomicUsize = AtomicUsize::new(0);

/// One of the [`MAX_LOOKUPS`] places, given back when dropped: so when the
/// lookup's thread ends, however it ends.
struct Lookup;

impl Lookup {
    fn begin() -> Option<Lookup> {
        LOOKUPS
            .try_update(Ordering::SeqCst, Ordering::SeqCst, |under_way| {
                (under_way < MAX_LOOKUPS).then_some(under_way + 1)
            })
            .ok()
            .map(|_| Lookup)
    }
}

impl Drop for Lookup {
    fn drop(&mut self) {
        LOOKUPS.fetch_sub(1, Ordering::SeqCst);
    }
}

/// What `work` gives, if it gives it before `until`; otherwise the failure
/// to answer with: `TimedOut`, and `work` is left running on its thread
/// with nobody to hear its answer. For work that can't be given a time
/// limit or interrupted (the system's lookup of a name), and that owns
/// nothing which must be closed.
fn within<T: Send + 'static>(
    until: Instant,
    work: impl FnOnce() -> T + Send + 'static,
) -> Result<T, Wire> {
    let Some(place) = Lookup::begin() else {
        return Err(failure(
            "TooMany",
            format!("{MAX_LOOKUPS} lookups of names are still under way"),
        ));
    };
    let (answer, heard) = mpsc::sync_channel(1);
    let started = std::thread::Builder::new()
        .name("lookup".into())
        .spawn(move || {
            let _place = place;
            // Nobody listens once the limit has passed: then it is dropped.
            let _ = answer.send(work());
        });
    if let Err(error) = started {
        return Err(system_failure(&error));
    }
    match heard.recv_timeout(until.saturating_duration_since(Instant::now())) {
        Ok(found) => Ok(found),
        Err(mpsc::RecvTimeoutError::Timeout) => Err(timed_out()),
        Err(mpsc::RecvTimeoutError::Disconnected) => Err(failure(
            "Other",
            "the lookup of the name stopped without an answer",
        )),
    }
}

fn timed_out() -> Wire {
    failure("TimedOut", "no connection was made in the time allowed")
}

/// The least an address is given while that much time is left: under it,
/// a slow but good first address would be given up on too soon.
const LEAST_SHARE: Duration = Duration::from_secs(2);

/// How long to give the next address, with `left` of the limit and
/// `addresses` still to try, this one included: an even share, so that one
/// which never answers can't use up the others' time, but at least
/// [`LEAST_SHARE`] while there is that much (Go's rule, `net.partialDeadline`).
fn share(left: Duration, addresses: usize) -> Duration {
    let even = left / u32::try_from(addresses.max(1)).unwrap_or(u32::MAX);
    even.max(LEAST_SHARE).min(left)
}

/// A connection to the first of `addresses` that answers before `until`,
/// each tried in turn, one socket at a time, for its [`share`] of the time
/// left; or the failure to answer with: the first address's, which is
/// `TimedOut` if it used up its share or there was no time for it. Once
/// `stop`, the descriptor of a stop pipe (or -1: none), has been written to
/// the time left is also what the stop allows ([`super::stop::due`]).
fn connect_to(
    addresses: &[SocketAddr],
    mut until: Instant,
    mut stop: RawFd,
) -> Result<TcpStream, Wire> {
    let mut first = None;
    for (tried, address) in addresses.iter().enumerate() {
        let left = until.saturating_duration_since(Instant::now());
        if left.is_zero() {
            first.get_or_insert_with(timed_out);
            break;
        }
        let own = Instant::now() + share(left, addresses.len() - tried);
        match connect_one(address, own, &mut until, &mut stop) {
            Ok(stream) => return Ok(stream),
            Err(error) => {
                first.get_or_insert_with(|| match error.kind() {
                    io::ErrorKind::TimedOut => timed_out(),
                    io::ErrorKind::ConnectionRefused => failure("Refused", error.to_string()),
                    _ => system_failure(&error),
                });
            }
        }
    }
    Err(first.unwrap_or_else(|| failure("NoSuchName", "the name has no address")))
}

/// A connection to `address`, its socket non-blocking, made before both
/// `own` and `until`: the standard library's `connect_timeout`, but it
/// watches `stop` too. When that is written to, `until` becomes what the
/// stop allows, if that is sooner, and `stop` -1, since it stays readable.
/// The socket is closed on every failure, being owned here.
fn connect_one(
    address: &SocketAddr,
    own: Instant,
    until: &mut Instant,
    stop: &mut RawFd,
) -> io::Result<TcpStream> {
    let stream = tcp_socket(address)?;
    stream.set_nonblocking(true)?;
    match rustix::net::connect(&stream, address) {
        Ok(()) => return Ok(stream),
        Err(rustix::io::Errno::INPROGRESS) => {}
        Err(error) => return Err(error.into()),
    }
    loop {
        // A negative descriptor is one `poll` skips.
        let mut fds = [
            watch(stream.as_raw_fd(), libc::POLLOUT),
            watch(*stop, libc::POLLIN),
        ];
        if !wait(&mut fds, Some(own.min(*until)))? {
            return Err(io::ErrorKind::TimedOut.into());
        }
        if fds[0].revents != 0 {
            // Linux says a refused connection is writable too.
            if fds[0].revents & (libc::POLLHUP | libc::POLLERR) != 0 {
                return Err(stream
                    .take_error()?
                    .unwrap_or_else(|| io::Error::other("no error set after POLLHUP")));
            }
            return Ok(stream);
        }
        *stop = -1;
        *until = super::stop::due().map_or(*until, |due| due.min(*until));
    }
}

/// An unconnected socket for `address`, as the standard library makes one:
/// closed in a program this one starts, and on macOS never raising `SIGPIPE`.
fn tcp_socket(address: &SocketAddr) -> io::Result<TcpStream> {
    use rustix::net::{AddressFamily, SocketFlags, SocketType, socket_with};
    let family = if address.is_ipv4() {
        AddressFamily::INET
    } else {
        AddressFamily::INET6
    };
    #[cfg(not(target_vendor = "apple"))]
    let socket = socket_with(family, SocketType::STREAM, SocketFlags::CLOEXEC, None)?;
    // macOS has no flag for it.
    #[cfg(target_vendor = "apple")]
    let socket = {
        let socket = socket_with(family, SocketType::STREAM, SocketFlags::empty(), None)?;
        rustix::io::fcntl_setfd(&socket, rustix::io::FdFlags::CLOEXEC)?;
        rustix::net::sockopt::set_socket_nosigpipe(&socket, true)?;
        socket
    };
    Ok(TcpStream::from(socket))
}

/// What a handle is of.
#[derive(Debug)]
enum Open {
    Listener(TcpListener),
    Socket(TcpStream),
}

/// A place in the table. `opened` is the count of handles opened when the
/// one here was (0: none ever was), kept after it closes so that the slot's
/// next handle is seen to be another. `key` is the top of that handle's
/// number.
#[derive(Debug, Default)]
struct Slot {
    opened: u64,
    key: u64,
    open: Option<Open>,
}

/// A program's open listeners and connections, and the pipe that stops a
/// waiting `accept`.
#[derive(Debug, Default)]
pub struct Net {
    slots: Vec<Slot>,
    /// The slots with nothing open, to use again.
    free: Vec<usize>,
    /// How many handles have ever been opened.
    opened: u64,
    /// Made by the first `net.listen` or `stop.heed`. A byte written to it
    /// (by the catcher of signals, once the program heeds:
    /// [`super::stop`]) is never read, so every `accept` from then on
    /// finds it readable and answers `Stopping`.
    stop: Option<(PipeReader, PipeWriter)>,
    /// Whether this program is the one [`super::stop`] would ask.
    heeds: bool,
}

impl Drop for Net {
    /// Closes what the program left open, newest first.
    fn drop(&mut self) {
        if self.heeds {
            super::stop::forget();
        }
        let mut open: Vec<&mut Slot> = self.slots.iter_mut().filter(|s| s.open.is_some()).collect();
        open.sort_by_key(|slot| std::cmp::Reverse(slot.opened));
        for slot in open {
            slot.open = None;
        }
    }
}

/// A failure, as the library's `Net.Error` reads it: one of its
/// constructors' names, and the system's words for a log.
fn failure(code: &str, why: impl Into<String>) -> Wire {
    Wire::Items(vec![Wire::Words(code.into()), Wire::Words(why.into())])
}

fn stale() -> Wire {
    failure("Stale", "the handle is not open")
}

fn wrong_shape(operation: &str) -> Wire {
    failure(
        "Other",
        format!("`{operation}` was given an argument of the wrong shape"),
    )
}

/// The failure an error from the system is, where no operation gives it a
/// meaning of its own.
fn system_failure(error: &io::Error) -> Wire {
    use io::ErrorKind as Kind;
    let code = match error.kind() {
        Kind::ConnectionReset | Kind::ConnectionAborted | Kind::BrokenPipe | Kind::NotConnected => {
            "PeerGone"
        }
        Kind::AddrInUse => "PortInUse",
        Kind::PermissionDenied => "NotAllowed",
        _ if matches!(
            error.raw_os_error(),
            Some(libc::EMFILE | libc::ENFILE | libc::ENOBUFS | libc::ENOMEM)
        ) =>
        {
            "TooMany"
        }
        _ => "Other",
    };
    failure(code, error.to_string())
}

/// A time limit in milliseconds, as a moment: `None` if it isn't a number
/// that is zero or more.
fn deadline(millis: &BigInt) -> Option<Instant> {
    if millis.sign() == num_bigint::Sign::Minus {
        return None;
    }
    let millis = u64::try_from(millis).map_or(MAX_WAIT_MILLIS, |m| m.min(MAX_WAIT_MILLIS));
    Some(Instant::now() + Duration::from_millis(millis))
}

/// `poll` on `fds` for at most `timeout` milliseconds (negative: for
/// ever): how many are ready.
// `poll` is how a wait gets a time limit and a second thing to wake it,
// which a blocking read or accept can't have; the standard library has no
// safe form of it.
#[allow(unsafe_code)]
fn poll(fds: &mut [libc::pollfd], timeout: i32) -> io::Result<usize> {
    // SAFETY: `fds` is a live, exclusively borrowed slice of `pollfd`, and
    // the length passed is its own, so the system reads and writes only
    // inside it. A descriptor in it that is closed or was never open is
    // reported in its `revents`, not undefined.
    let ready = unsafe { libc::poll(fds.as_mut_ptr(), fds.len() as libc::nfds_t, timeout) };
    if ready < 0 {
        Err(io::Error::last_os_error())
    } else {
        Ok(ready as usize)
    }
}

/// Waits until one of `fds` has something (its `revents` then say what) or
/// `until` passes; `None` waits for ever. Whether one has. An interrupted
/// wait goes on with the time left.
fn wait(fds: &mut [libc::pollfd], until: Option<Instant>) -> io::Result<bool> {
    loop {
        let timeout = match until {
            None => -1,
            Some(until) => {
                let left = until.saturating_duration_since(Instant::now());
                // Rounded up, so that a wait with time left never spins.
                let millis = left.as_nanos().div_ceil(1_000_000);
                i32::try_from(millis).unwrap_or(i32::MAX)
            }
        };
        match poll(fds, timeout) {
            Ok(0) if timeout >= 0 && until.is_none_or(|until| Instant::now() >= until) => {
                return Ok(false);
            }
            Ok(0) => {}
            Ok(_) => return Ok(true),
            Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
            Err(error) => return Err(error),
        }
    }
}

fn watch(fd: RawFd, events: libc::c_short) -> libc::pollfd {
    libc::pollfd {
        fd,
        events,
        revents: 0,
    }
}

impl Net {
    /// The slot a handle's number names, if that handle is open. Every
    /// operation reaches a socket only through this.
    fn slot_of(&self, handle: &Wire) -> Option<usize> {
        let Wire::Number(number) = handle else {
            return None;
        };
        if number.sign() == num_bigint::Sign::Minus {
            return None;
        }
        let slot = (number.iter_u64_digits().next().unwrap_or(0) as usize) & (MAX_OPEN - 1);
        let found = self.slots.get(slot)?;
        // The whole number, so the count and the key as well as the slot.
        (found.open.is_some() && Self::number(found, slot) == *number).then_some(slot)
    }

    /// The number of the handle in the table's `slot`th place, `found`.
    fn number(found: &Slot, slot: usize) -> BigInt {
        let key = BigInt::from(found.key) << (64 + SLOT_BITS);
        key | (BigInt::from(found.opened) << SLOT_BITS) | BigInt::from(slot)
    }

    fn find(&self, handle: &Wire) -> Option<&Open> {
        self.slots[self.slot_of(handle)?].open.as_ref()
    }

    /// Whether another handle may be opened.
    fn has_room(&self) -> bool {
        self.slots.len() - self.free.len() < MAX_OPEN && self.opened < u64::MAX
    }

    /// Puts `open` in the table: its handle's number. Only with
    /// [`Net::has_room`].
    fn insert(&mut self, open: Open) -> Wire {
        self.opened += 1;
        let slot = self.free.pop().unwrap_or_else(|| {
            self.slots.push(Slot::default());
            self.slots.len() - 1
        });
        self.slots[slot] = Slot {
            opened: self.opened,
            key: crate::host::random_seed(),
            open: Some(open),
        };
        Wire::Number(Self::number(&self.slots[slot], slot))
    }

    /// The stop pipe's reading end, once there is a pipe.
    fn stop_fd(&self) -> Option<RawFd> {
        self.stop.as_ref().map(|(read, _)| read.as_raw_fd())
    }

    /// `net.listen`: `Items [Number interface, Number port]`, where
    /// interface 0 is 127.0.0.1 and 1 is 0.0.0.0, and port 0 lets the
    /// system choose. Answers `Items [Number handle, Number port]`, the
    /// port being the one listened on.
    pub fn listen(&mut self, argument: Wire) -> Wire {
        let Wire::Items(items) = argument else {
            return wrong_shape("net.listen");
        };
        let [Wire::Number(interface), Wire::Number(port)] = items.as_slice() else {
            return wrong_shape("net.listen");
        };
        let address = match u8::try_from(interface) {
            Ok(0) => Ipv4Addr::LOCALHOST,
            Ok(1) => Ipv4Addr::UNSPECIFIED,
            _ => return wrong_shape("net.listen"),
        };
        let Ok(port) = u16::try_from(port) else {
            return failure(
                "Other",
                format!("{port} is not a port: the largest is 65535"),
            );
        };
        if !self.has_room() {
            return failure("TooMany", format!("{MAX_OPEN} handles are open"));
        }
        if let Err(error) = self.stop_pipe() {
            return system_failure(&error);
        }
        // The standard library's `bind` turns address reuse on (on Unix),
        // so a restarted service can listen at once.
        let listening = TcpListener::bind((address, port)).and_then(|listener| {
            listener.set_nonblocking(true)?;
            let port = listener.local_addr()?.port();
            Ok((listener, port))
        });
        match listening {
            Ok((listener, port)) => Wire::Items(vec![
                self.insert(Open::Listener(listener)),
                Wire::Number(port.into()),
            ]),
            Err(error) => system_failure(&error),
        }
    }

    /// `net.accept`: a listener's `Number handle`. Waits for a caller, with
    /// no time limit, and answers the connection's `Number handle`; or
    /// `Stopping`, at once and from then on, when the stop pipe has been
    /// written to.
    pub fn accept(&mut self, argument: Wire) -> Wire {
        loop {
            // Found again each time round: nothing is borrowed across the
            // wait, and the descriptors polled are the table's own.
            let Some(Open::Listener(listener)) = self.find(&argument) else {
                return stale();
            };
            if !self.has_room() {
                // A program asked to stop is told so even with no room for
                // a caller: its loop tries again after a pause, and a pause
                // no longer waits, so `TooMany` here would spin it.
                let mut stop = [watch(self.stop_fd().unwrap_or(-1), libc::POLLIN)];
                if matches!(wait(&mut stop, Some(Instant::now())), Ok(true)) {
                    return failure("Stopping", "the program has been asked to stop");
                }
                return failure("TooMany", format!("{MAX_OPEN} handles are open"));
            }
            let mut fds = [
                watch(listener.as_raw_fd(), libc::POLLIN),
                // A negative descriptor is one `poll` skips.
                watch(self.stop_fd().unwrap_or(-1), libc::POLLIN),
            ];
            if let Err(error) = wait(&mut fds, None) {
                return system_failure(&error);
            }
            if fds[1].revents != 0 {
                return failure("Stopping", "the program has been asked to stop");
            }
            match listener.accept() {
                Ok((stream, _)) => {
                    // No delay: an answer goes when it is sent, not when
                    // the caller has acknowledged the piece before it,
                    // which a caller may put off for tens of milliseconds.
                    // Only a tuning, so its failing is nothing: macOS
                    // refuses it (`EINVAL`) for a caller who has already
                    // reset, and that socket says `PeerGone` when used.
                    let _ = stream.set_nodelay(true);
                    if let Err(error) = stream.set_nonblocking(true) {
                        return system_failure(&error);
                    }
                    return self.insert(Open::Socket(stream));
                }
                // The caller left before it was accepted, or another wake
                // had nothing behind it: wait for the next.
                Err(error)
                    if matches!(
                        error.kind(),
                        io::ErrorKind::WouldBlock
                            | io::ErrorKind::Interrupted
                            | io::ErrorKind::ConnectionAborted
                    ) => {}
                Err(error) => return system_failure(&error),
            }
        }
    }

    /// `net.connect`: `Items [Words host, Number port, Number millis]`,
    /// where `host` is an address (`127.0.0.1`, `::1`) or a name for the
    /// system to look up. Answers the connection's `Number handle`; or
    /// `NoSuchName` if the lookup fails or finds no address, `Refused` if
    /// nothing listens there, `TimedOut` if `millis` milliseconds pass
    /// first, lookup included (at once and with no lookup, for a limit of
    /// zero), and otherwise as the system says. A name's addresses are
    /// tried in the system's order ([`connect_to`]).
    ///
    /// A program that asked for a clean stop and is asked to stop has only
    /// until [`super::stop::due`], as for [`Net::send`]: `TimedOut` then
    /// too. A lookup under way at that moment goes on to its own limit.
    pub fn connect(&mut self, argument: Wire) -> Wire {
        let Wire::Items(items) = argument else {
            return wrong_shape("net.connect");
        };
        let [Wire::Words(host), Wire::Number(port), Wire::Number(millis)] = items.as_slice() else {
            return wrong_shape("net.connect");
        };
        let Some(mut until) = deadline(millis) else {
            return wrong_shape("net.connect");
        };
        // Only a program that heeds has anyone to ask it to stop.
        let stop = self.stop_fd().filter(|_| self.heeds).unwrap_or(-1);
        if self.heeds {
            until = super::stop::due().map_or(until, |due| due.min(until));
        }
        let Ok(port) = u16::try_from(port) else {
            return failure(
                "Other",
                format!("{port} is not a port: the largest is 65535"),
            );
        };
        if !self.has_room() {
            return failure("TooMany", format!("{MAX_OPEN} handles are open"));
        }
        // Before any lookup: with no time there is nothing to look a name
        // up for, and a lookup begun can't be stopped.
        if Instant::now() >= until {
            return timed_out();
        }
        let addresses = match host.parse::<IpAddr>() {
            Ok(address) => vec![SocketAddr::new(address, port)],
            Err(_) => {
                let name = host.clone();
                let looked_up = within(until, move || {
                    (name.as_str(), port)
                        .to_socket_addrs()
                        .map(Iterator::collect::<Vec<_>>)
                });
                match looked_up {
                    Ok(Ok(addresses)) => addresses,
                    // The standard library doesn't say why a lookup failed
                    // but in words, and nothing is decided on words: a
                    // name the system couldn't ask about is here too.
                    Ok(Err(error)) => return failure("NoSuchName", error.to_string()),
                    Err(failed) => return failed,
                }
            }
        };
        match connect_to(&addresses, until, stop) {
            Ok(stream) => {
                // As for an accepted caller: only a tuning.
                let _ = stream.set_nodelay(true);
                self.insert(Open::Socket(stream))
            }
            Err(failed) => failed,
        }
    }

    /// `net.receive`: `Items [Number handle, Number millis]`. Answers what
    /// has arrived as `Bytes`, at most [`MAX_RECEIVE`] of it, without
    /// waiting for more; `Number 0` if the caller hung up; `Number 1` if
    /// nothing arrived in `millis` milliseconds.
    pub fn receive(&mut self, argument: Wire) -> Wire {
        let Wire::Items(items) = argument else {
            return wrong_shape("net.receive");
        };
        let [handle, Wire::Number(millis)] = items.as_slice() else {
            return wrong_shape("net.receive");
        };
        let Some(until) = deadline(millis) else {
            return wrong_shape("net.receive");
        };
        let Some(Open::Socket(stream)) = self.find(handle) else {
            return stale();
        };
        let mut stream: &TcpStream = stream;
        let mut buffer = vec![0; MAX_RECEIVE];
        // Whether the system has said there is something to read: if the
        // read then finds nothing, the time limit is looked at here, so it
        // holds even against a system that keeps saying so.
        let mut woken = false;
        loop {
            match stream.read(&mut buffer) {
                Ok(0) => return Wire::Number(0.into()),
                Ok(count) => {
                    buffer.truncate(count);
                    buffer.shrink_to_fit();
                    return Wire::Bytes(buffer);
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    if woken && Instant::now() >= until {
                        return Wire::Number(1.into());
                    }
                    match wait(&mut [watch(stream.as_raw_fd(), libc::POLLIN)], Some(until)) {
                        Ok(true) => woken = true,
                        Ok(false) => return Wire::Number(1.into()),
                        Err(error) => return system_failure(&error),
                    }
                }
                Err(error) => return system_failure(&error),
            }
        }
    }

    /// `net.send`: `Items [Number handle, Items [Bytes…], Number millis]`.
    /// Sends every piece, in order, and answers `Number 0` (not `Absent`,
    /// which is what a host that does nothing answers); or `TooSlow` if
    /// the caller hasn't taken them all in `millis` milliseconds, when some
    /// may have gone.
    ///
    /// A program that asked for a clean stop and is asked to stop has only
    /// until [`super::stop::due`], if that is sooner, whether the send was
    /// under way or is begun afterwards: `TooSlow` then too. Being asked
    /// ends nothing by itself.
    pub fn send(&mut self, argument: Wire) -> Wire {
        match self.send_pieces("net.send", argument, false) {
            Ok(_) => Wire::Number(0.into()),
            Err(failed) => failed,
        }
    }

    /// `net.sendWatching`: [`Net::send`], but where it would wait for the
    /// other side to take more it also stops as soon as there is something
    /// to receive, a hang-up included. Answers how many bytes the system
    /// took, `Number taken`: all of them, or fewer if it stopped. It looks
    /// for something to receive only when it has to wait, so what goes at
    /// once goes whole.
    pub fn send_watching(&mut self, argument: Wire) -> Wire {
        match self.send_pieces("net.sendWatching", argument, true) {
            Ok(taken) => Wire::Number(taken.into()),
            Err(failed) => failed,
        }
    }

    /// Sends the pieces of `operation`'s `argument`: how many bytes went,
    /// which is fewer than all only if `watching` and something came.
    fn send_pieces(
        &mut self,
        operation: &str,
        argument: Wire,
        watching: bool,
    ) -> Result<usize, Wire> {
        let Wire::Items(items) = argument else {
            return Err(wrong_shape(operation));
        };
        let [handle, Wire::Items(pieces), Wire::Number(millis)] = items.as_slice() else {
            return Err(wrong_shape(operation));
        };
        // Before anything is sent: a malformed call sends nothing.
        if !pieces.iter().all(|piece| matches!(piece, Wire::Bytes(_))) {
            return Err(wrong_shape(operation));
        }
        let Some(mut until) = deadline(millis) else {
            return Err(wrong_shape(operation));
        };
        // Watched until it is written to, which is for good: only a program
        // that heeds has anyone to write to it. A negative descriptor is
        // one `poll` skips.
        let mut stop = self.stop_fd().filter(|_| self.heeds).unwrap_or(-1);
        let Some(Open::Socket(stream)) = self.find(handle) else {
            return Err(stale());
        };
        let mut stream: &TcpStream = stream;
        // The pieces go to the system together, so that a short answer is
        // one packet, not one for each piece.
        let mut pieces: Vec<IoSlice> = pieces
            .iter()
            .filter_map(|piece| match piece {
                Wire::Bytes(piece) if !piece.is_empty() => Some(IoSlice::new(piece)),
                _ => None,
            })
            .collect();
        let mut rest = pieces.as_mut_slice();
        let mut taken = 0;
        let events = if watching {
            libc::POLLOUT | libc::POLLIN
        } else {
            libc::POLLOUT
        };
        // As in `receive`: woken and then refused, the limit is looked at.
        let mut woken = false;
        while !rest.is_empty() {
            // A caller who has left is an error here, not a signal:
            // `SIGPIPE` is ignored by every program that runs this.
            match stream.write_vectored(rest) {
                Ok(0) => return Err(failure("PeerGone", "the connection takes no more bytes")),
                // Some of it went: on with what is left, which never
                // starts with an empty piece.
                Ok(count) => {
                    taken += count;
                    IoSlice::advance_slices(&mut rest, count);
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    if woken && Instant::now() >= until {
                        return Err(failure(
                            "TooSlow",
                            "the caller didn't take the bytes in time",
                        ));
                    }
                    let mut fds = [watch(stream.as_raw_fd(), events), watch(stop, libc::POLLIN)];
                    match wait(&mut fds, Some(until)) {
                        Ok(true) => {
                            if watching && fds[0].revents & libc::POLLIN != 0 {
                                return Ok(taken);
                            }
                            if fds[1].revents != 0 {
                                stop = -1;
                                until = super::stop::due().map_or(until, |due| due.min(until));
                            }
                            // Woken by the stop alone, the write is tried
                            // again all the same, and then the limit looked at.
                            woken = true;
                        }
                        Ok(false) => {
                            return Err(failure(
                                "TooSlow",
                                "the caller didn't take the bytes in time",
                            ));
                        }
                        Err(error) => return Err(system_failure(&error)),
                    }
                }
                // What macOS sometimes says of a write to a connection that
                // is being taken down, where it means a broken pipe (Go
                // issue 51538, Ruby bug 14713).
                #[cfg(target_vendor = "apple")]
                Err(error) if error.raw_os_error() == Some(libc::EPROTOTYPE) => {
                    return Err(failure("PeerGone", error.to_string()));
                }
                Err(error) => return Err(system_failure(&error)),
            }
        }
        Ok(taken)
    }

    /// `net.finish`: a connection's `Number handle`. Says we will send no
    /// more, so the caller sees the end of what was sent, while what it
    /// sends can still be received: closing with its bytes unread would
    /// reset the connection, and it could lose the answer just written
    /// (RFC 9112 §9.6). It doesn't wait. A send afterwards is `PeerGone`.
    /// Anything else, a caller already gone, or a second finish does
    /// nothing. Answers `Absent`.
    pub fn finish(&mut self, argument: Wire) -> Wire {
        if let Some(Open::Socket(stream)) = self.find(&argument) {
            let _ = stream.shutdown(std::net::Shutdown::Write);
        }
        Wire::Absent
    }

    /// `net.close`: a connection's `Number handle`. Closes it; anything
    /// else, a listener's handle included, or one closed already, does
    /// nothing. Answers `Absent`.
    pub fn close(&mut self, argument: Wire) -> Wire {
        self.shut(&argument, |open| matches!(open, Open::Socket(_)))
    }

    /// `net.stopListening`: a listener's `Number handle`. Stops listening and gives
    /// the port back; anything else, a connection's handle included, or a
    /// listener stopped already, does nothing. Answers `Absent`.
    pub fn stop_listening(&mut self, argument: Wire) -> Wire {
        self.shut(&argument, |open| matches!(open, Open::Listener(_)))
    }

    /// Closes what `handle` names, if it is of the kind `wanted` passes.
    fn shut(&mut self, handle: &Wire, wanted: fn(&Open) -> bool) -> Wire {
        if let Some(slot) = self.slot_of(handle)
            && self.slots[slot].open.as_ref().is_some_and(wanted)
        {
            self.slots[slot].open = None;
            self.free.push(slot);
        }
        Wire::Absent
    }

    /// `clock.pause`'s wait: for `length`, or until the stop pipe has been
    /// written to, if that comes first. Once it has, a pause doesn't wait
    /// at all: a loop that pauses before trying `accept` again then finds
    /// `Stopping` at once.
    pub fn pause(&mut self, length: Duration) {
        // A negative descriptor is one `poll` skips, so with no pipe yet
        // this is only the wait. An error from the system ends it early,
        // which a pause may do.
        let mut fds = [watch(self.stop_fd().unwrap_or(-1), libc::POLLIN)];
        let _ = wait(&mut fds, Some(Instant::now() + length));
    }

    /// The stop pipe's writing end, the pipe made if there is none yet.
    fn stop_pipe(&mut self) -> io::Result<&PipeWriter> {
        if self.stop.is_none() {
            self.stop = Some(io::pipe()?);
        }
        Ok(&self.stop.as_ref().expect("just made").1)
    }

    /// `stop.asked`: whether the program has been asked to stop, `Number 1`
    /// or `Number 0`. It doesn't wait. For a program in the middle of
    /// something, which no `accept` will tell.
    pub fn asked(&mut self, _: Wire) -> Wire {
        let mut stop = [watch(self.stop_fd().unwrap_or(-1), libc::POLLIN)];
        let asked = matches!(wait(&mut stop, Some(Instant::now())), Ok(true));
        Wire::Number(u8::from(asked).into())
    }

    /// `stop.heed`: `Number millis`, at most a day. From now on the first
    /// signal that would end the program asks it to stop instead
    /// ([`super::stop`]): `accept` answers `Stopping` and a pause ends, and
    /// the program has that long to end. Answers `Absent`; anything but a
    /// number that is zero or more changes nothing, and nor does a system
    /// that won't give a pipe: the program is then ended at once, as if it
    /// had never asked.
    pub fn heed(&mut self, argument: Wire) -> Wire {
        if let Wire::Number(millis) = argument
            && millis.sign() != num_bigint::Sign::Minus
            && let Ok(wake) = self.stop_pipe().and_then(PipeWriter::try_clone)
        {
            let millis = u64::try_from(&millis).map_or(MAX_WAIT_MILLIS, |m| m.min(MAX_WAIT_MILLIS));
            super::stop::heed(wake, Duration::from_millis(millis));
            self.heeds = true;
        }
        Wire::Absent
    }

    /// Asks the program to stop, as the catcher of signals does: from now
    /// on `accept` answers `Stopping`.
    #[cfg(test)]
    fn ask_to_stop(&mut self) {
        let (_, write) = self.stop.as_mut().expect("a listener has been made");
        write.write_all(&[1]).expect("write to the stop pipe");
    }
}

#[cfg(test)]
mod tests {
    use std::net::Shutdown;

    use super::*;

    fn number(n: impl Into<BigInt>) -> Wire {
        Wire::Number(n.into())
    }

    fn code(answer: &Wire) -> &str {
        match answer {
            Wire::Items(items) => match items.as_slice() {
                [Wire::Words(code), Wire::Words(_)] => code,
                _ => panic!("not a failure: {answer:?}"),
            },
            _ => panic!("not a failure: {answer:?}"),
        }
    }

    /// A listener on the loopback interface, on a port the system chose.
    fn listen(net: &mut Net) -> (Wire, u16) {
        let Wire::Items(items) = net.listen(Wire::Items(vec![number(0), number(0)])) else {
            panic!("not listening")
        };
        let [handle, Wire::Number(port)] = items.as_slice() else {
            panic!("not a handle and a port")
        };
        (handle.clone(), u16::try_from(port).expect("a port"))
    }

    fn call(port: u16) -> TcpStream {
        TcpStream::connect((Ipv4Addr::LOCALHOST, port)).expect("connect")
    }

    fn receive(net: &mut Net, socket: &Wire, millis: u64) -> Wire {
        net.receive(Wire::Items(vec![socket.clone(), number(millis)]))
    }

    fn send(net: &mut Net, socket: &Wire, pieces: &[&[u8]], millis: u64) -> Wire {
        let pieces = pieces.iter().map(|p| Wire::Bytes(p.to_vec())).collect();
        net.send(Wire::Items(vec![
            socket.clone(),
            Wire::Items(pieces),
            number(millis),
        ]))
    }

    #[test]
    fn bytes_go_there_and_back_and_a_hang_up_is_seen() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let mut caller = call(port);
        let socket = net.accept(listener.clone());
        caller.write_all(b"hello").expect("write");
        assert_eq!(
            receive(&mut net, &socket, 5000),
            Wire::Bytes(b"hello".to_vec())
        );
        assert_eq!(
            send(&mut net, &socket, &[b"wor", b"", b"ld"], 5000),
            number(0)
        );
        let mut got = [0; 5];
        caller.read_exact(&mut got).expect("read");
        assert_eq!(&got, b"world");
        caller.shutdown(Shutdown::Write).expect("shutdown");
        assert_eq!(receive(&mut net, &socket, 5000), number(0));
    }

    fn connect(net: &mut Net, host: &str, port: u16, millis: u64) -> Wire {
        net.connect(Wire::Items(vec![
            Wire::Words(host.into()),
            number(port),
            number(millis),
        ]))
    }

    /// How many handles the table has open.
    fn open(net: &Net) -> usize {
        net.slots.iter().filter(|slot| slot.open.is_some()).count()
    }

    /// Held by each test that looks a name up: the count of lookups under
    /// way is the process's, and one test fills it.
    fn looking_up() -> std::sync::MutexGuard<'static, ()> {
        static ONE_AT_A_TIME: std::sync::Mutex<()> = std::sync::Mutex::new(());
        ONE_AT_A_TIME
            .lock()
            .unwrap_or_else(std::sync::PoisonError::into_inner)
    }

    #[test]
    fn a_connection_made_by_address_talks_both_ways() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let ours = connect(&mut net, "127.0.0.1", port, 5000);
        assert!(matches!(ours, Wire::Number(_)), "{ours:?}");
        let theirs = net.accept(listener);
        assert_eq!(send(&mut net, &ours, &[b"ping"], 5000), number(0));
        assert_eq!(
            receive(&mut net, &theirs, 5000),
            Wire::Bytes(b"ping".to_vec())
        );
        assert_eq!(send(&mut net, &theirs, &[b"pong"], 5000), number(0));
        assert_eq!(
            receive(&mut net, &ours, 5000),
            Wire::Bytes(b"pong".to_vec())
        );
        // Closed as any socket is, and stale afterwards.
        net.close(ours.clone());
        assert_eq!(receive(&mut net, &theirs, 5000), number(0));
        assert_eq!(code(&receive(&mut net, &ours, 1)), "Stale");
    }

    /// `localhost` may be `::1` first, where nothing of ours listens: the
    /// next address is then tried, inside the one limit.
    #[test]
    fn a_name_is_looked_up_and_its_addresses_tried_until_one_answers() {
        let _one = looking_up();
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let ours = connect(&mut net, "localhost", port, 20_000);
        assert!(matches!(ours, Wire::Number(_)), "{ours:?}");
        assert!(matches!(net.accept(listener), Wire::Number(_)));
    }

    /// A port nothing listens on, many times: each is refused, nothing is
    /// put in the table, and the process has the descriptors it had.
    #[test]
    fn a_port_nobody_listens_on_is_refused_and_nothing_is_left_open() {
        let mut net = Net::default();
        let port = {
            let gone = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a listener");
            gone.local_addr().expect("its address").port()
        };
        let lowest = || {
            TcpListener::bind((Ipv4Addr::LOCALHOST, 0))
                .expect("a listener")
                .as_raw_fd()
        };
        let before = lowest();
        for _ in 0..500 {
            assert_eq!(code(&connect(&mut net, "127.0.0.1", port, 5000)), "Refused");
        }
        assert_eq!(open(&net), 0);
        // Other tests of this process may hold a few open at this moment.
        let after = lowest();
        assert!(after < before + 64, "descriptors: {before} then {after}");
    }

    /// `.invalid` is no name anywhere (RFC 2606), so no resolver has to be
    /// reached for this, and one that can't be reached says the same.
    #[test]
    fn a_name_with_no_address_is_no_such_name() {
        let _one = looking_up();
        let mut net = Net::default();
        for name in ["nowhere.invalid", "", "not a name"] {
            let answer = connect(&mut net, name, 80, 60_000);
            assert_eq!(code(&answer), "NoSuchName", "{name:?}: {answer:?}");
        }
        assert_eq!(open(&net), 0);
    }

    #[test]
    fn a_limit_of_no_time_is_timed_out_at_once_and_opens_nothing() {
        let _one = looking_up();
        let mut net = Net::default();
        let (_listener, port) = listen(&mut net);
        assert_eq!(code(&connect(&mut net, "127.0.0.1", port, 0)), "TimedOut");
        assert_eq!(code(&connect(&mut net, "localhost", port, 0)), "TimedOut");
        assert_eq!(open(&net), 1);
    }

    /// The lookup is the system's and can't be hurried: past the limit it
    /// is left behind, and the answer is there at the limit.
    #[test]
    fn work_that_outlasts_the_limit_is_given_up_on_at_the_limit() {
        let _one = looking_up();
        let started = Instant::now();
        let slow = within(started + Duration::from_millis(40), || {
            std::thread::sleep(Duration::from_millis(1500));
            7
        });
        let waited = started.elapsed();
        assert_eq!(code(&slow.expect_err("too slow")), "TimedOut");
        assert!(waited >= Duration::from_millis(40), "{waited:?}");
        assert!(waited < Duration::from_millis(1400), "{waited:?}");
        assert_eq!(
            within(Instant::now() + Duration::from_secs(20), || 7),
            Ok(7)
        );
    }

    /// Only so many lookups may be under way, given up on or not, and a
    /// place comes back when its lookup ends.
    #[test]
    fn lookups_under_way_are_counted_and_capped() {
        let _one = looking_up();
        let (release, held) = mpsc::channel::<()>();
        let held = std::sync::Arc::new(std::sync::Mutex::new(held));
        let mut refused = None;
        // A lookup an earlier test gave up on may still hold a place.
        for _ in 0..=MAX_LOOKUPS {
            let held = held.clone();
            let answer = within(Instant::now(), move || {
                let _ = held.lock().map(|held| held.recv());
            });
            let failed = answer.expect_err("no time was allowed");
            if code(&failed) == "TooMany" {
                refused = Some(failed);
                break;
            }
            assert_eq!(code(&failed), "TimedOut");
        }
        assert!(refused.is_some(), "one more than the cap was let through");
        // Every lookup held ends, and the places are free again.
        drop(release);
        let until = Instant::now() + Duration::from_secs(20);
        while within(Instant::now() + Duration::from_secs(5), || 7) != Ok(7) {
            assert!(Instant::now() < until, "the places never came back");
            std::thread::sleep(Duration::from_millis(10));
        }
    }

    /// A listener on the loopback interface that answers nobody, and the
    /// callers that fill its queue, to be kept while it should stay
    /// silent. Nothing accepts from it, so once the system's queue for it
    /// is full a request to connect is dropped, on Linux and macOS both,
    /// and the caller is left waiting: callers are added until the first
    /// one that isn't answered (about 130: the standard library asks for a
    /// queue of 128). `None`, with a line saying so, if the process may
    /// not open enough descriptors to fill it.
    fn silent() -> Option<(TcpListener, Vec<TcpStream>, SocketAddr)> {
        let listener = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a listener");
        let address = listener.local_addr().expect("its address");
        let mut held = Vec::new();
        for _ in 0..600 {
            match TcpStream::connect_timeout(&address, Duration::from_millis(250)) {
                Ok(caller) => held.push(caller),
                Err(error) if error.kind() == io::ErrorKind::TimedOut => {
                    return Some((listener, held, address));
                }
                Err(error) => {
                    eprintln!(
                        "SKIPPED a listener that answers nobody: after {} callers, {error}",
                        held.len()
                    );
                    return None;
                }
            }
        }
        panic!("the queue of a listener that accepts nobody never filled");
    }

    /// The limit ends the wait for a listener that never answers, and the
    /// socket that never connected is not in the table.
    #[test]
    fn a_listener_that_never_answers_is_timed_out_at_the_limit_and_nothing_is_left_open() {
        let Some((_listener, _held, address)) = silent() else {
            return;
        };
        let mut net = Net::default();
        let started = Instant::now();
        let answer = connect(&mut net, "127.0.0.1", address.port(), 150);
        let waited = started.elapsed();
        assert_eq!(code(&answer), "TimedOut");
        assert!(waited >= Duration::from_millis(150), "{waited:?}");
        assert!(waited < Duration::from_secs(20), "{waited:?}");
        assert_eq!(open(&net), 0);
    }

    /// The first address of a name never answers and the second does: the
    /// first gets its share of the time, not all of it, and the second is
    /// reached inside the one limit.
    #[test]
    fn an_address_that_never_answers_leaves_time_for_the_next() {
        let Some((_listener, _held, never)) = silent() else {
            return;
        };
        let answering = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a listener");
        let answers = answering.local_addr().expect("its address");
        let started = Instant::now();
        let connected = connect_to(&[never, answers], started + Duration::from_secs(6), -1);
        let waited = started.elapsed();
        let stream = connected.unwrap_or_else(|failed| panic!("{failed:?} after {waited:?}"));
        assert_eq!(stream.peer_addr().expect("its peer"), answers);
        // Half of six seconds went on the first.
        assert!(waited >= Duration::from_millis(2900), "{waited:?}");
        assert!(waited < Duration::from_millis(5500), "{waited:?}");
        // With nobody answering, the whole limit is used and no more, and
        // the answer is the first one's.
        let started = Instant::now();
        let failed = connect_to(&[never, never], started + Duration::from_millis(400), -1);
        let waited = started.elapsed();
        assert_eq!(code(&failed.expect_err("nobody answers")), "TimedOut");
        assert!(waited >= Duration::from_millis(400), "{waited:?}");
        assert!(waited < Duration::from_secs(5), "{waited:?}");
    }

    /// Asked to stop 200 ms into a connect of a minute, to a listener that
    /// never answers: it ends when the stop is due, and one begun after
    /// that waits no more. (SW-8175: it took its minute.)
    #[test]
    fn a_connect_under_way_ends_when_the_stop_is_due() {
        let _one = super::super::stop::one_at_a_time();
        let Some((_listener, _held, never)) = silent() else {
            return;
        };
        let limit = Duration::from_millis(1500);
        let mut net = Net::default();
        net.heed(number(limit.as_millis() as u64));
        let asker = std::thread::spawn(|| {
            std::thread::sleep(Duration::from_millis(200));
            let asked = Instant::now();
            assert!(super::super::stop::ask().is_some());
            asked
        });
        let answer = connect(&mut net, "127.0.0.1", never.port(), 60_000);
        let ended = Instant::now();
        assert_eq!(code(&answer), "TimedOut");
        let took = ended - asker.join().expect("the asker");
        assert!(took >= limit, "{took:?}");
        assert!(took < Duration::from_secs(20), "{took:?}");

        let answer = connect(&mut net, "127.0.0.1", never.port(), 60_000);
        assert_eq!(code(&answer), "TimedOut");
        assert!(ended.elapsed() < Duration::from_secs(20));
        assert_eq!(open(&net), 0);
    }

    /// A program asked to stop still connects, for the request it has in
    /// hand, while the stop allows. The socket is a non-blocking one.
    #[test]
    fn a_connect_begun_after_the_stop_is_asked_for_is_made() {
        let _one = super::super::stop::one_at_a_time();
        let mut net = Net::default();
        net.heed(number(60_000));
        assert!(super::super::stop::ask().is_some());
        let answering = TcpListener::bind((Ipv4Addr::LOCALHOST, 0)).expect("a listener");
        let port = answering.local_addr().expect("its address").port();
        let ours = connect(&mut net, "127.0.0.1", port, 60_000);
        let Some(Open::Socket(stream)) = net.find(&ours) else {
            panic!("not connected: {ours:?}")
        };
        let mut stream: &TcpStream = stream;
        let read = stream.read(&mut [0]).expect_err("nothing was sent");
        assert_eq!(read.kind(), io::ErrorKind::WouldBlock);
    }

    /// The same over IPv6, where the machine has it.
    #[test]
    fn a_connection_is_made_over_ipv6() {
        let Ok(answering) = TcpListener::bind((std::net::Ipv6Addr::LOCALHOST, 0)) else {
            eprintln!("SKIPPED a connection over IPv6: this machine has no ::1");
            return;
        };
        let port = answering.local_addr().expect("its address").port();
        let mut net = Net::default();
        let ours = connect(&mut net, "::1", port, 60_000);
        assert!(matches!(ours, Wire::Number(_)), "{ours:?}");
        drop(answering);
        assert_eq!(code(&connect(&mut net, "::1", port, 60_000)), "Refused");
    }

    /// An address's share: an even part of what is left, but two seconds
    /// while there are two, and never more than is left.
    #[test]
    fn an_address_gets_an_even_share_of_at_least_two_seconds() {
        let seconds = Duration::from_secs;
        assert_eq!(share(seconds(10), 2), seconds(5));
        assert_eq!(share(seconds(9), 3), seconds(3));
        assert_eq!(share(seconds(3), 2), seconds(2));
        assert_eq!(share(seconds(3), 30), seconds(2));
        assert_eq!(share(seconds(1), 2), seconds(1));
        assert_eq!(share(seconds(7), 1), seconds(7));
        assert_eq!(share(seconds(7), 0), seconds(7));
        assert_eq!(share(Duration::ZERO, 3), Duration::ZERO);
    }

    /// With no time allowed there is nothing to look a name up for: no
    /// lookup is started, so none is left under way, and the answer is
    /// `TimedOut` even when every place for a lookup is taken.
    #[test]
    fn a_connect_by_name_with_no_time_starts_no_lookup() {
        let _one = looking_up();
        let mut net = Net::default();
        let (release, held) = mpsc::channel::<()>();
        let held = std::sync::Arc::new(std::sync::Mutex::new(held));
        loop {
            let held = held.clone();
            let failed = within(Instant::now(), move || {
                let _ = held.lock().map(|held| held.recv());
            })
            .expect_err("no time was allowed");
            if code(&failed) == "TooMany" {
                break;
            }
        }
        for _ in 0..40 {
            assert_eq!(code(&connect(&mut net, "localhost", 80, 0)), "TimedOut");
        }
        drop(release);
    }

    #[test]
    fn a_malformed_connect_is_an_error_answer_and_opens_nothing() {
        let mut net = Net::default();
        let host = || Wire::Words("127.0.0.1".into());
        for answer in [
            net.connect(Wire::Absent),
            net.connect(host()),
            net.connect(Wire::Items(vec![host(), number(80)])),
            net.connect(Wire::Items(vec![number(1), number(80), number(1)])),
            net.connect(Wire::Items(vec![host(), number(65536), number(1)])),
            net.connect(Wire::Items(vec![host(), number(-1), number(1)])),
            net.connect(Wire::Items(vec![host(), number(80), number(-1)])),
            net.connect(Wire::Items(vec![host(), number(80), Wire::Absent])),
        ] {
            assert_eq!(code(&answer), "Other", "{answer:?}");
        }
        assert_eq!(open(&net), 0);
    }

    #[test]
    fn a_full_table_connects_to_nothing() {
        let mut net = Net::default();
        let (_listener, port) = listen(&mut net);
        net.opened = u64::MAX;
        assert_eq!(code(&connect(&mut net, "127.0.0.1", port, 5000)), "TooMany");
    }

    #[test]
    fn a_silent_caller_times_out_and_the_next_is_served() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let _silent = call(port);
        let first = net.accept(listener.clone());
        assert_eq!(receive(&mut net, &first, 20), number(1));
        assert_eq!(receive(&mut net, &first, 0), number(1));
        net.close(first);
        let mut second = call(port);
        let socket = net.accept(listener);
        second.write_all(b"x").expect("write");
        assert_eq!(receive(&mut net, &socket, 5000), Wire::Bytes(b"x".to_vec()));
    }

    #[test]
    fn a_closed_wrong_kind_or_invented_handle_is_stale() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let _caller = call(port);
        let socket = net.accept(listener.clone());

        // The other kind.
        assert_eq!(code(&receive(&mut net, &listener, 1)), "Stale");
        assert_eq!(code(&send(&mut net, &listener, &[b"x"], 1)), "Stale");
        assert_eq!(code(&net.accept(socket.clone())), "Stale");

        // Closed, then closed again, which does nothing.
        assert_eq!(net.close(socket.clone()), Wire::Absent);
        assert_eq!(net.close(socket.clone()), Wire::Absent);
        assert_eq!(code(&receive(&mut net, &socket, 1)), "Stale");
        assert_eq!(code(&send(&mut net, &socket, &[b"x"], 1)), "Stale");

        // The slot is used again, and its old handle still finds nothing.
        let _again = call(port);
        let reused = net.accept(listener.clone());
        let (Wire::Number(old), Wire::Number(new)) = (&socket, &reused) else {
            panic!("handles are numbers")
        };
        let slot = |n: &BigInt| n % BigInt::from(MAX_OPEN);
        assert_eq!(slot(old), slot(new));
        assert_ne!(old, new);
        assert_eq!(code(&receive(&mut net, &socket, 1)), "Stale");
        assert_eq!(net.close(socket), Wire::Absent);
        assert_eq!(receive(&mut net, &reused, 1), number(1));

        // Invented: a slot never used, an open slot at a count not yet
        // reached, huge, negative, and not a number.
        let two_to_64 = BigInt::from(1u8) << 64;
        let two_to_200 = BigInt::from(1u8) << 200;
        for invented in [
            number(0),
            number(1),
            // The listener's own number, but for its key.
            number(MAX_OPEN as u64),
            number(MAX_OPEN as u64 + 7),
            number(99 * MAX_OPEN as u64),
            number(-1),
            number(two_to_64),
            number(two_to_200),
            Wire::Absent,
            Wire::Words("1024".into()),
            Wire::Items(vec![reused.clone()]),
        ] {
            assert_eq!(
                code(&receive(&mut net, &invented, 1)),
                "Stale",
                "{invented:?}"
            );
            assert_eq!(code(&send(&mut net, &invented, &[b"x"], 1)), "Stale");
            assert_eq!(code(&net.accept(invented.clone())), "Stale");
            assert_eq!(net.close(invented), Wire::Absent);
        }
        // None of that closed anything.
        assert_eq!(receive(&mut net, &reused, 1), number(1));
    }

    /// One table's handle means nothing to another's, though each is the
    /// first its table opened, in the same slot.
    #[test]
    fn a_handle_from_another_table_is_stale() {
        let mut net = Net::default();
        let (ours, _) = listen(&mut net);
        let mut other = Net::default();
        let (theirs, _) = listen(&mut other);
        assert_ne!(ours, theirs);
        assert_eq!(code(&other.accept(ours.clone())), "Stale");
        assert_eq!(code(&net.accept(theirs.clone())), "Stale");
        // And closing by one closes nothing of the other's.
        assert_eq!(other.close(ours.clone()), Wire::Absent);
        assert!(net.find(&ours).is_some());
        // The key is all that tells them apart: without it they are equal.
        let low = |handle: &Wire| match handle {
            Wire::Number(n) => n % (BigInt::from(1u8) << (64 + SLOT_BITS)),
            _ => panic!("handles are numbers"),
        };
        assert_eq!(low(&ours), low(&theirs));
    }

    #[test]
    fn a_malformed_argument_is_an_error_answer() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let mut caller = call(port);
        let socket = net.accept(listener);
        let bytes = || Wire::Items(vec![Wire::Bytes(b"x".to_vec())]);
        for answer in [
            net.listen(Wire::Absent),
            net.listen(Wire::Items(vec![number(0)])),
            net.listen(Wire::Items(vec![number(2), number(0)])),
            net.listen(Wire::Items(vec![number(-1), number(0)])),
            net.listen(Wire::Items(vec![number(0), number(65536)])),
            net.listen(Wire::Items(vec![number(0), number(-1)])),
            net.listen(Wire::Items(vec![number(0), Wire::Words("80".into())])),
            net.receive(Wire::Absent),
            net.receive(socket.clone()),
            net.receive(Wire::Items(vec![socket.clone()])),
            net.receive(Wire::Items(vec![socket.clone(), number(-1)])),
            net.receive(Wire::Items(vec![socket.clone(), Wire::Absent])),
            net.send(Wire::Absent),
            net.send(Wire::Items(vec![socket.clone(), bytes()])),
            net.send(Wire::Items(vec![socket.clone(), bytes(), number(-1)])),
            net.send(Wire::Items(vec![
                socket.clone(),
                Wire::Bytes(b"x".to_vec()),
                number(1),
            ])),
            net.send(Wire::Items(vec![
                socket.clone(),
                Wire::Items(vec![
                    Wire::Bytes(b"sent?".to_vec()),
                    Wire::Words("x".into()),
                ]),
                number(1),
            ])),
        ] {
            assert_eq!(code(&answer), "Other", "{answer:?}");
        }
        // Nothing of the malformed sends went, and the socket still works.
        assert_eq!(send(&mut net, &socket, &[b"ok"], 5000), number(0));
        let mut got = [0; 2];
        caller.read_exact(&mut got).expect("read");
        assert_eq!(&got, b"ok");
        // A time limit past a day is a day, not an error.
        caller.write_all(b"y").expect("write");
        let long = BigInt::from(1u8) << 100;
        assert_eq!(
            net.receive(Wire::Items(vec![socket, number(long)])),
            Wire::Bytes(b"y".to_vec())
        );
    }

    #[test]
    fn a_caller_who_never_reads_is_too_slow() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let _caller = call(port);
        let socket = net.accept(listener);
        let megabyte = vec![7u8; 1 << 20];
        // More than the two socket buffers hold, whatever their size.
        let pieces: Vec<&[u8]> = (0..64).map(|_| megabyte.as_slice()).collect();
        assert_eq!(code(&send(&mut net, &socket, &pieces, 50)), "TooSlow");
    }

    fn send_watching(net: &mut Net, socket: &Wire, bytes: &[u8], millis: u64) -> Wire {
        net.send_watching(Wire::Items(vec![
            socket.clone(),
            Wire::Items(vec![Wire::Bytes(bytes.to_vec())]),
            number(millis),
        ]))
    }

    /// A caller that says "no" at once and doesn't read: a send that watches
    /// stops long before its limit, says how much went, and what came is
    /// received. The caller then finds exactly that much.
    #[test]
    fn a_send_that_watches_stops_when_something_arrives_and_says_how_much_went() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let mut caller = call(port);
        let socket = net.accept(listener);
        caller.write_all(b"no").expect("write");
        let much = vec![7u8; 64 << 20];
        let started = Instant::now();
        let Wire::Number(taken) = send_watching(&mut net, &socket, &much, 60_000) else {
            panic!("not a count")
        };
        assert!(started.elapsed() < Duration::from_secs(20));
        let taken = usize::try_from(&taken).expect("a count");
        assert!(taken > 0 && taken < much.len(), "{taken}");
        assert_eq!(receive(&mut net, &socket, 0), Wire::Bytes(b"no".to_vec()));
        net.close(socket);
        let mut got = Vec::new();
        caller.read_to_end(&mut got).expect("read to the end");
        assert_eq!(got.len(), taken);
    }

    /// With nothing to receive it is a send: whole to a caller who reads,
    /// late or not, and `TooSlow` at the limit to one who never does. A
    /// hang-up is something to receive.
    #[test]
    fn a_send_that_watches_and_hears_nothing_is_a_send() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let much = vec![7u8; 64 << 20];

        let mut caller = call(port);
        let socket = net.accept(listener.clone());
        // Said before a short send: what goes at once goes whole.
        caller.write_all(b"early").expect("write");
        std::thread::sleep(Duration::from_millis(50));
        assert_eq!(send_watching(&mut net, &socket, b"hi", 5000), number(2u64));
        assert_eq!(send_watching(&mut net, &socket, b"", 5000), number(0u64));
        assert_eq!(
            receive(&mut net, &socket, 0),
            Wire::Bytes(b"early".to_vec())
        );
        let size = much.len();
        let reader = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(200));
            let mut got = vec![0; size + 2];
            caller.read_exact(&mut got).expect("every byte");
            got
        });
        assert_eq!(
            send_watching(&mut net, &socket, &much, 60_000),
            number(size as u64)
        );
        assert!(reader.join().expect("the reader")[2..] == much);

        let _silent = call(port);
        let socket = net.accept(listener.clone());
        assert_eq!(
            code(&send_watching(&mut net, &socket, &much, 50)),
            "TooSlow"
        );

        let ending = call(port);
        let socket = net.accept(listener);
        ending
            .shutdown(std::net::Shutdown::Write)
            .expect("no more to say");
        assert!(matches!(
            send_watching(&mut net, &socket, &much, 60_000),
            Wire::Number(_)
        ));
        assert_eq!(receive(&mut net, &socket, 0), number(0u64));
    }

    /// What had arrived is received after a send that failed: one that ran
    /// out of time, and one to a caller who said it and hung up with the
    /// bytes unread, which resets the connection.
    #[test]
    fn what_had_arrived_is_received_after_a_failed_send() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let much = vec![7u8; 64 << 20];
        for leaves in [false, true] {
            let mut caller = call(port);
            let socket = net.accept(listener.clone());
            caller.write_all(b"too much").expect("write");
            let caller = if leaves {
                let leaver = std::thread::spawn(move || {
                    std::thread::sleep(Duration::from_millis(200));
                    drop(caller);
                });
                Err(leaver)
            } else {
                Ok(caller)
            };
            let limit = if leaves { 60_000 } else { 100 };
            let answer = send(&mut net, &socket, &[&much], limit);
            assert_eq!(code(&answer), if leaves { "PeerGone" } else { "TooSlow" });
            assert_eq!(
                receive(&mut net, &socket, 0),
                Wire::Bytes(b"too much".to_vec()),
                "the caller left: {leaves}"
            );
            if let Err(leaver) = caller {
                leaver.join().expect("the caller");
            }
        }
    }

    /// A program that heeds, with `limit` to stop in, a caller connected to
    /// it, and more than the two socket buffers hold to send it.
    fn heeding(limit: Duration) -> (Net, Wire, TcpStream, Vec<u8>) {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let caller = call(port);
        let socket = net.accept(listener);
        net.heed(number(limit.as_millis() as u64));
        (net, socket, caller, vec![7u8; 64 << 20])
    }

    /// Asked to stop 200 ms into a send of a minute, to a caller who never
    /// reads: the send ends when the stop is due. One begun after that
    /// waits no more, and what the system takes at once still goes.
    #[test]
    fn a_send_under_way_ends_when_the_stop_is_due_and_not_when_it_is_asked_for() {
        let _one = super::super::stop::one_at_a_time();
        let limit = Duration::from_millis(1500);
        let (mut net, socket, caller, much) = heeding(limit);
        let asker = std::thread::spawn(|| {
            std::thread::sleep(Duration::from_millis(200));
            let asked = Instant::now();
            assert!(super::super::stop::ask().is_some());
            asked
        });
        let answer = send(&mut net, &socket, &[&much], 60_000);
        let ended = Instant::now();
        assert_eq!(code(&answer), "TooSlow");
        let took = ended - asker.join().expect("the asker");
        assert!(took >= limit, "{took:?}");
        assert!(took < Duration::from_secs(20), "{took:?}");

        let started = Instant::now();
        assert_eq!(code(&send(&mut net, &socket, &[&much], 60_000)), "TooSlow");
        assert!(started.elapsed() < Duration::from_secs(20));
        drop(caller);
        let (listener, port) = listen(&mut net);
        // Past `accept`, which only says `Stopping` now.
        let next = call(port);
        let Some(Open::Listener(listening)) = net.find(&listener) else {
            panic!("not listening")
        };
        // The table's listeners never wait, and the caller may not be here yet.
        listening.set_nonblocking(false).expect("blocking");
        let (theirs, _) = listening.accept().expect("the caller");
        theirs.set_nonblocking(true).expect("no blocking");
        let next_socket = net.insert(Open::Socket(theirs));
        assert_eq!(send(&mut net, &next_socket, &[b"bye"], 60_000), number(0));
        drop(next);
    }

    /// The same, but the caller starts to read after the stop is asked for:
    /// it gets every byte.
    #[test]
    fn a_send_under_way_at_a_stop_is_finished_if_the_caller_takes_it_in_time() {
        let _one = super::super::stop::one_at_a_time();
        let (mut net, socket, mut caller, much) = heeding(Duration::from_secs(60));
        let size = much.len();
        let reader = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(200));
            assert!(super::super::stop::ask().is_some());
            std::thread::sleep(Duration::from_millis(300));
            let mut got = vec![0; size];
            caller.read_exact(&mut got).expect("every byte");
            got
        });
        assert_eq!(send(&mut net, &socket, &[&much], 60_000), number(0));
        assert!(reader.join().expect("the reader") == much);
    }

    /// The send's own limit stands when it is sooner than the stop's.
    #[test]
    fn a_send_s_own_limit_stands_when_the_stop_s_is_later() {
        let _one = super::super::stop::one_at_a_time();
        let (mut net, socket, _caller, much) = heeding(Duration::from_secs(60));
        assert!(super::super::stop::ask().is_some());
        let started = Instant::now();
        assert_eq!(code(&send(&mut net, &socket, &[&much], 300)), "TooSlow");
        let waited = started.elapsed();
        assert!(waited >= Duration::from_millis(300), "{waited:?}");
        assert!(waited < Duration::from_secs(20), "{waited:?}");
    }

    /// A connection whose caller has reset it: closing a socket with bytes
    /// unread makes the close a reset.
    fn reset(net: &mut Net, listener: &Wire, port: u16) -> Wire {
        let caller = call(port);
        let socket = net.accept(listener.clone());
        assert_eq!(send(net, &socket, &[b"unread"], 5000), number(0));
        std::thread::sleep(Duration::from_millis(50));
        drop(caller);
        std::thread::sleep(Duration::from_millis(50));
        socket
    }

    #[test]
    fn a_caller_who_resets_is_gone() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let socket = reset(&mut net, &listener, port);
        assert_eq!(code(&receive(&mut net, &socket, 2000)), "PeerGone");
        // The same when it is found by sending.
        let socket = reset(&mut net, &listener, port);
        let megabyte = vec![7u8; 1 << 20];
        let mut last = number(0);
        for _ in 0..64 {
            last = send(&mut net, &socket, &[&megabyte], 2000);
            if last != number(0) {
                break;
            }
        }
        assert_eq!(code(&last), "PeerGone");
    }

    #[test]
    fn the_table_is_full_at_its_limit_and_a_close_frees_a_place() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        // Connections to ourselves would take two descriptors each, past
        // what a test process may open, so the table is filled with
        // listeners, which take one.
        let mut held = Vec::new();
        while held.len() + 1 < MAX_OPEN {
            let answer = net.listen(Wire::Items(vec![number(0), number(0)]));
            let Wire::Items(items) = &answer else {
                panic!("{answer:?}")
            };
            if matches!(items[0], Wire::Words(_)) {
                // The process's own limit came first, which is `TooMany`
                // too; the table's limit isn't reached.
                assert_eq!(code(&answer), "TooMany");
                eprintln!(
                    "SKIPPED the table's limit: this process may open only {} descriptors",
                    held.len()
                );
                return;
            }
            held.push(items[0].clone());
        }
        let _caller = call(port);
        assert_eq!(code(&net.accept(listener.clone())), "TooMany");
        assert_eq!(
            code(&net.listen(Wire::Items(vec![number(0), number(0)]))),
            "TooMany"
        );
        net.stop_listening(held.pop().expect("one held"));
        let socket = net.accept(listener);
        assert!(matches!(socket, Wire::Number(_)), "{socket:?}");
    }

    /// Past the last count there is no handle to give, and none is given
    /// twice.
    #[test]
    fn the_count_of_handles_stops_at_its_end() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        net.opened = u64::MAX;
        assert_eq!(
            code(&net.listen(Wire::Items(vec![number(0), number(0)]))),
            "TooMany"
        );
        let _caller = call(port);
        assert_eq!(code(&net.accept(listener)), "TooMany");
    }

    /// A time limit is waited out in full before the answer says it passed.
    #[test]
    fn a_time_limit_is_not_cut_short() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let _caller = call(port);
        let socket = net.accept(listener);
        let started = Instant::now();
        assert_eq!(receive(&mut net, &socket, 80), number(1));
        let waited = started.elapsed();
        assert!(waited >= Duration::from_millis(80), "{waited:?}");
        assert!(waited < Duration::from_secs(20), "{waited:?}");
        let megabyte = vec![7u8; 1 << 20];
        let pieces: Vec<&[u8]> = (0..64).map(|_| megabyte.as_slice()).collect();
        let started = Instant::now();
        assert_eq!(code(&send(&mut net, &socket, &pieces, 80)), "TooSlow");
        let waited = started.elapsed();
        assert!(waited >= Duration::from_millis(80), "{waited:?}");
        assert!(waited < Duration::from_secs(20), "{waited:?}");
    }

    /// Pieces of many sizes, more than the socket's buffers hold, so the
    /// system takes them a part at a time: the caller gets every byte once,
    /// in order.
    #[test]
    fn many_pieces_arrive_whole_and_in_order_through_partial_writes() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let pieces: Vec<Vec<u8>> = (0..300usize)
            .map(|i| vec![i as u8; (i * 7919) % 40_000])
            .collect();
        let whole = pieces.concat();
        let size = whole.len();
        let caller = std::thread::spawn(move || {
            let mut caller = call(port);
            let mut got = Vec::new();
            let mut buffer = [0; 1000];
            while got.len() < size {
                // Slowly at first, so that the sender's buffer fills.
                if got.len() < 20_000 {
                    std::thread::sleep(Duration::from_millis(2));
                }
                let count = caller.read(&mut buffer).expect("read");
                assert_ne!(count, 0, "the end came early");
                got.extend_from_slice(&buffer[..count]);
            }
            got
        });
        let socket = net.accept(listener);
        let slices: Vec<&[u8]> = pieces.iter().map(Vec::as_slice).collect();
        assert_eq!(send(&mut net, &socket, &slices, 30_000), number(0));
        assert!(caller.join().expect("the caller") == whole);
    }

    /// Makes `caller`'s close a reset: one with no time to linger.
    #[allow(unsafe_code)]
    fn reset_on_close(caller: &TcpStream) {
        let linger = libc::linger {
            l_onoff: 1,
            l_linger: 0,
        };
        // SAFETY: the descriptor is a live socket's, and the value passed
        // is a `linger` of the size given.
        let set = unsafe {
            libc::setsockopt(
                caller.as_raw_fd(),
                libc::SOL_SOCKET,
                libc::SO_LINGER,
                (&raw const linger).cast(),
                size_of::<libc::linger>() as libc::socklen_t,
            )
        };
        assert_eq!(set, 0, "no lingering");
    }

    /// A caller who connects and resets before it is accepted is still a
    /// connection, which says so when it is used: on macOS the system
    /// refuses to set anything on such a socket, and that must not be
    /// `accept`'s answer, or any caller could make `accept` fail.
    #[test]
    fn a_caller_who_reset_before_it_was_accepted_is_a_socket_that_is_gone() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        for _ in 0..20 {
            let caller = call(port);
            // Closing with no time to linger is a reset.
            reset_on_close(&caller);
            drop(caller);
            std::thread::sleep(Duration::from_millis(5));
            let _patient = call(port);
            let socket = net.accept(listener.clone());
            assert!(matches!(socket, Wire::Number(_)), "{socket:?}");
            // Either the one who reset, where the system still hands it
            // over, or the patient one.
            let answer = receive(&mut net, &socket, 20);
            assert!(
                answer == number(1) || answer == number(0) || code(&answer) == "PeerGone",
                "{answer:?}"
            );
            // Whichever it was, the queue is emptied for the next turn.
            net.close(socket);
        }
    }

    /// More pieces than the system takes in one write (1,024): they still
    /// all arrive, in order.
    #[test]
    fn more_pieces_than_one_write_takes_all_arrive() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let mut caller = call(port);
        let socket = net.accept(listener);
        let bytes: Vec<u8> = (0..2000usize).map(|i| (i % 251) as u8).collect();
        let pieces: Vec<&[u8]> = bytes.chunks(1).collect();
        assert_eq!(send(&mut net, &socket, &pieces, 5000), number(0));
        let mut got = vec![0; bytes.len()];
        caller.read_exact(&mut got).expect("read");
        assert!(got == bytes);
    }

    /// Each handle's key is its own, so one handle's number doesn't give
    /// another's: the next count, or another slot, with the same key is
    /// nothing.
    #[test]
    fn a_handle_worked_out_from_another_is_stale() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let _caller = call(port);
        let socket = net.accept(listener.clone());
        let (Wire::Number(first), Wire::Number(second)) = (&listener, &socket) else {
            panic!("handles are numbers")
        };
        let key = |n: &BigInt| n >> (64 + SLOT_BITS);
        assert_ne!(key(first), key(second));
        // The socket's number as the listener's would have it: the next
        // count, in the next slot.
        let guessed = number(first + (BigInt::from(1u8) << SLOT_BITS) + 1);
        assert_eq!(code(&receive(&mut net, &guessed, 1)), "Stale");
        // And the listener's, from the socket's.
        let guessed = number(second - (BigInt::from(1u8) << SLOT_BITS) - 1);
        assert_eq!(code(&net.accept(guessed)), "Stale");
    }

    #[test]
    fn closing_and_stopping_each_take_only_their_own_kind() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let mut caller = call(port);
        let socket = net.accept(listener.clone());
        assert_eq!(net.close(listener.clone()), Wire::Absent);
        assert_eq!(net.stop_listening(socket.clone()), Wire::Absent);
        // Both are as they were.
        caller.write_all(b"x").expect("write");
        assert_eq!(receive(&mut net, &socket, 5000), Wire::Bytes(b"x".to_vec()));
        let _second = call(port);
        assert!(matches!(net.accept(listener.clone()), Wire::Number(_)));
        assert_eq!(net.stop_listening(listener.clone()), Wire::Absent);
        assert_eq!(code(&net.accept(listener)), "Stale");
        assert_eq!(net.close(socket.clone()), Wire::Absent);
        assert_eq!(code(&receive(&mut net, &socket, 1)), "Stale");
    }

    /// Thousands of callers, one after another: the table stays at two
    /// places and the process at the descriptors it had, so nothing is kept
    /// for a connection once it is closed.
    #[test]
    fn connections_in_turn_leave_nothing_behind() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        // The lowest free descriptor, which is what the system gives next.
        let lowest = || {
            TcpListener::bind((Ipv4Addr::LOCALHOST, 0))
                .expect("a listener")
                .as_raw_fd()
        };
        let before = lowest();
        let mut seen = std::collections::BTreeSet::new();
        for turn in 0..3000 {
            let caller = call(port);
            let socket = net.accept(listener.clone());
            assert!(matches!(socket, Wire::Number(_)), "{turn}: {socket:?}");
            assert!(seen.insert(format!("{socket:?}")), "{turn}: a number twice");
            if turn % 3 == 0 {
                assert_eq!(send(&mut net, &socket, &[b"x"], 5000), number(0));
            }
            // Closed by us first, by the caller first, and after a finish.
            match turn % 3 {
                0 => {
                    net.close(socket);
                    drop(caller);
                }
                1 => {
                    drop(caller);
                    net.close(socket);
                }
                _ => {
                    net.finish(socket.clone());
                    net.close(socket);
                }
            }
        }
        assert!(net.slots.len() <= 2, "{} places", net.slots.len());
        // Other tests of this process may hold a few open at this moment.
        let after = lowest();
        assert!(after < before + 64, "descriptors: {before} then {after}");
    }

    #[test]
    fn a_port_in_use_is_refused_and_free_again_at_once() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let again = Wire::Items(vec![number(0), number(port)]);
        assert_eq!(code(&net.listen(again.clone())), "PortInUse");
        // A connection made and closed leaves the port in a state that only
        // address reuse lets a new listener take straight away.
        let caller = call(port);
        let socket = net.accept(listener.clone());
        net.close(socket);
        drop(caller);
        net.stop_listening(listener);
        let Wire::Items(items) = net.listen(again) else {
            panic!("not an answer")
        };
        assert_eq!(items[1], number(port));
    }

    #[test]
    fn a_waiting_accept_is_woken_to_stop_and_stays_stopped() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        net.ask_to_stop();
        assert_eq!(code(&net.accept(listener.clone())), "Stopping");
        // A caller waiting doesn't change that.
        let _caller = call(port);
        assert_eq!(code(&net.accept(listener.clone())), "Stopping");
        // Nor does a table with no room, which was `TooMany` before.
        net.opened = u64::MAX;
        assert_eq!(code(&net.accept(listener)), "Stopping");
    }

    #[test]
    fn asked_says_whether_the_program_has_been_asked_to_stop() {
        let mut net = Net::default();
        // With no pipe yet, nobody can have asked.
        assert_eq!(net.asked(Wire::Absent), number(0));
        let _listening = listen(&mut net);
        assert_eq!(net.asked(Wire::Absent), number(0));
        net.ask_to_stop();
        assert_eq!(net.asked(Wire::Absent), number(1));
        assert_eq!(net.asked(number(7)), number(1));
    }

    #[test]
    fn a_stop_wakes_an_accept_that_is_already_waiting() {
        let mut net = Net::default();
        let (listener, _) = listen(&mut net);
        let mut writer = net
            .stop
            .as_ref()
            .expect("a pipe")
            .1
            .try_clone()
            .expect("another writing end");
        let waker = std::thread::spawn(move || {
            std::thread::sleep(Duration::from_millis(100));
            writer.write_all(&[1]).expect("write to the stop pipe");
        });
        let started = Instant::now();
        assert_eq!(code(&net.accept(listener)), "Stopping");
        assert!(started.elapsed() >= Duration::from_millis(50));
        waker.join().expect("the waker");
    }

    /// The staged close: the caller has sent more than was read, and still
    /// gets the whole answer, because we finish, read to its end, and only
    /// then close.
    #[test]
    fn finishing_before_closing_gets_the_whole_answer_to_a_caller_with_bytes_unread() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let caller = std::thread::spawn(move || {
            let mut caller = call(port);
            caller.write_all(&vec![1u8; 300_000]).expect("write");
            caller.shutdown(Shutdown::Write).expect("shutdown");
            let mut answer = Vec::new();
            caller.read_to_end(&mut answer).expect("read to the end");
            answer
        });
        let socket = net.accept(listener);
        let Wire::Bytes(first) = receive(&mut net, &socket, 5000) else {
            panic!("nothing arrived")
        };
        assert!(first.len() <= MAX_RECEIVE);
        let answer = vec![2u8; 100_000];
        assert_eq!(send(&mut net, &socket, &[&answer], 5000), number(0));
        assert_eq!(net.finish(socket.clone()), Wire::Absent);
        // A second finish is nothing, and nothing more can be sent.
        assert_eq!(net.finish(socket.clone()), Wire::Absent);
        assert_eq!(code(&send(&mut net, &socket, &[b"more"], 5000)), "PeerGone");
        let mut unread = first.len();
        loop {
            match receive(&mut net, &socket, 5000) {
                Wire::Bytes(more) => unread += more.len(),
                end => {
                    assert_eq!(end, number(0));
                    break;
                }
            }
        }
        assert_eq!(unread, 300_000);
        net.close(socket);
        assert_eq!(caller.join().expect("the caller"), answer);
    }

    #[test]
    fn finishing_a_listener_or_a_stale_handle_does_nothing() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        assert_eq!(net.finish(listener.clone()), Wire::Absent);
        assert_eq!(net.finish(number(12345)), Wire::Absent);
        assert_eq!(net.finish(Wire::Absent), Wire::Absent);
        // The listener still listens.
        let gone = call(port);
        let socket = net.accept(listener);
        // A caller already gone: still nothing.
        drop(gone);
        std::thread::sleep(Duration::from_millis(50));
        assert_eq!(net.finish(socket.clone()), Wire::Absent);
        net.close(socket.clone());
        assert_eq!(net.finish(socket), Wire::Absent);
    }

    #[test]
    fn a_pause_ends_early_once_the_program_is_asked_to_stop() {
        let mut net = Net::default();
        let started = Instant::now();
        net.pause(Duration::from_millis(30));
        assert!(started.elapsed() >= Duration::from_millis(30));
        let _listening = listen(&mut net);
        net.ask_to_stop();
        let started = Instant::now();
        net.pause(Duration::from_secs(30));
        assert!(started.elapsed() < Duration::from_secs(5));
    }

    #[test]
    fn dropping_the_table_closes_what_was_left_open() {
        let mut net = Net::default();
        let (listener, port) = listen(&mut net);
        let mut caller = call(port);
        let _socket = net.accept(listener);
        drop(net);
        // The caller sees the end of the connection, and the port is free.
        let mut rest = Vec::new();
        caller
            .set_read_timeout(Some(Duration::from_secs(5)))
            .expect("a time limit");
        assert_eq!(caller.read_to_end(&mut rest).expect("read"), 0);
        assert!(TcpStream::connect((Ipv4Addr::LOCALHOST, port)).is_err());
    }
}
