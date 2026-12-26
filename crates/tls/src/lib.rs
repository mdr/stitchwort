//! Throwaway, for the figures of SW-8629: a TLS client session over a
//! connected, non-blocking socket, all waiting by `poll` with the time left,
//! as `super::net` waits. Not reviewed, not for users.
//!
//! A crate of its own so that its code is in members of the runtime library
//! that a linker only opens for a program that names [`sw_use_tls`]: AWS-LC's
//! assembly can't be stripped from one it has opened, so in the runtime's
//! crate it cost every program 0.7 MB. `dev/tls-measure` compiles this same
//! file into a program of its own.
//!
//! Three things have no switch: the certificate is checked, the name is
//! checked, and nothing older than TLS 1.2 is spoken.

use std::io::{self, Read, Write};
use std::net::TcpStream;
use std::os::fd::AsRawFd;
use std::sync::{Arc, OnceLock};
use std::time::{Duration, Instant};

use rustls::pki_types::ServerName;
use rustls::{ClientConfig, ClientConnection, crypto::CryptoProvider};

use stitchwort_rt::host::session::{Fault, Got, Session};

/// Gives `net.secure` its body. The one way in.
#[allow(unsafe_code)]
// SAFETY: no other symbol of the program has this name.
#[unsafe(no_mangle)]
pub extern "C" fn sw_use_tls() {
    stitchwort_rt::host::net::use_secure(secure);
}

#[allow(deprecated)] // ring's, since rustls 0.23.48
fn provider() -> CryptoProvider {
    #[cfg(feature = "aws")]
    return rustls::crypto::aws_lc_rs::default_provider();
    #[cfg(all(feature = "ring", not(feature = "aws")))]
    return rustls::crypto::ring::default_provider();
}

/// The one configuration, made at the first secured connection: on Linux
/// that is when the system's certificates are read.
fn config() -> Result<Arc<ClientConfig>, Fault> {
    static CONFIG: OnceLock<Result<Arc<ClientConfig>, String>> = OnceLock::new();
    CONFIG
        .get_or_init(|| {
            let provider = Arc::new(provider());
            let verifier = rustls_platform_verifier::Verifier::new(provider.clone())
                .map_err(|error| error.to_string())?;
            let config = ClientConfig::builder_with_provider(provider)
                .with_safe_default_protocol_versions()
                .map_err(|error| error.to_string())?
                // rustls's name for any verifier but its own; this one is
                // the system's checking, chain and name.
                .dangerous()
                .with_custom_certificate_verifier(Arc::new(verifier))
                .with_no_client_auth();
            Ok(Arc::new(config))
        })
        .clone()
        .map_err(|why| Fault::new("NoCertificates", why))
}

struct Tls {
    connection: ClientConnection,
    socket: TcpStream,
}

impl std::fmt::Debug for Tls {
    fn fmt(&self, f: &mut std::fmt::Formatter<'_>) -> std::fmt::Result {
        write!(f, "Tls({:?})", self.socket)
    }
}

/// Waits for `events` on `socket` until `until`: whether they came.
#[allow(unsafe_code)]
fn wait(socket: &TcpStream, events: libc::c_short, until: Instant) -> io::Result<bool> {
    loop {
        let left = until.saturating_duration_since(Instant::now());
        let millis = i32::try_from(left.as_nanos().div_ceil(1_000_000)).unwrap_or(i32::MAX);
        let mut fd = libc::pollfd {
            fd: socket.as_raw_fd(),
            events,
            revents: 0,
        };
        // SAFETY: one live, exclusively borrowed `pollfd`, and a count of 1.
        match unsafe { libc::poll(&raw mut fd, 1, millis) } {
            0 if Instant::now() >= until => return Ok(false),
            0 => {}
            n if n > 0 => return Ok(true),
            _ => {
                let error = io::Error::last_os_error();
                if error.kind() != io::ErrorKind::Interrupted {
                    return Err(error);
                }
            }
        }
    }
}

fn failed(error: &io::Error) -> Fault {
    use io::ErrorKind as Kind;
    let code = match error.kind() {
        Kind::ConnectionReset
        | Kind::ConnectionAborted
        | Kind::BrokenPipe
        | Kind::NotConnected
        | Kind::UnexpectedEof => "PeerGone",
        _ => "Other",
    };
    Fault::new(code, error.to_string())
}

impl Tls {
    /// Sends the records that are ready: `false` if the time passed first.
    fn flush(&mut self, until: Instant) -> Result<bool, Fault> {
        while self.connection.wants_write() {
            match self.connection.write_tls(&mut self.socket) {
                Ok(_) => {}
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    if !wait(&self.socket, libc::POLLOUT, until).map_err(|e| failed(&e))? {
                        return Ok(false);
                    }
                }
                Err(error) => return Err(failed(&error)),
            }
        }
        Ok(true)
    }

    /// Takes in what has arrived, waiting for it: `None` if the time passed
    /// first, otherwise how many bytes (0: the other side hung up).
    fn pull(&mut self, until: Instant) -> Result<Option<usize>, Fault> {
        loop {
            match self.connection.read_tls(&mut self.socket) {
                Ok(count) => {
                    if let Err(error) = self.connection.process_new_packets() {
                        // The alert that says why goes out if it can at once.
                        let _ = self.flush(Instant::now());
                        let code = match error {
                            rustls::Error::InvalidCertificate(_) => "NotTrusted",
                            _ => "NotSecure",
                        };
                        return Err(Fault::new(code, error.to_string()));
                    }
                    return Ok(Some(count));
                }
                Err(error) if error.kind() == io::ErrorKind::Interrupted => {}
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {
                    if !wait(&self.socket, libc::POLLIN, until).map_err(|e| failed(&e))? {
                        return Ok(None);
                    }
                }
                Err(error) => return Err(failed(&error)),
            }
        }
    }
}

/// `socket`, connected and non-blocking, secured with the machine called
/// `name` before `until`. On any failure the socket is closed.
pub fn secure(socket: TcpStream, name: &str, until: Instant) -> Result<Box<dyn Session>, Fault> {
    let late = || {
        Fault::new(
            "TimedOut",
            "no secure connection was made in the time allowed",
        )
    };
    let name = ServerName::try_from(name.to_owned())
        .map_err(|error| Fault::new("Other", error.to_string()))?;
    let connection =
        ClientConnection::new(config()?, name).map_err(|e| Fault::new("Other", e.to_string()))?;
    let mut tls = Tls { connection, socket };
    while tls.connection.is_handshaking() {
        // Looked at every time round, so that a peer that sends a byte at a
        // time has no longer than one that sends nothing.
        if Instant::now() >= until || !tls.flush(until)? {
            return Err(late());
        }
        if !tls.connection.is_handshaking() {
            break;
        }
        match tls.pull(until)? {
            None => return Err(late()),
            Some(0) => return Err(Fault::new("PeerGone", "hung up during the handshake")),
            Some(_) => {}
        }
    }
    if !tls.flush(until)? {
        return Err(late());
    }
    Ok(Box::new(tls))
}

impl Session for Tls {
    fn receive(&mut self, buffer: &mut [u8], until: Instant) -> Result<Got, Fault> {
        loop {
            match self.connection.reader().read(buffer) {
                Ok(0) => return Ok(Got::End),
                Ok(count) => return Ok(Got::Bytes(count)),
                Err(error) if error.kind() == io::ErrorKind::WouldBlock => {}
                // Hung up without saying so: what came may have been cut
                // short by somebody else, so it is not `End`.
                Err(error) => return Err(failed(&error)),
            }
            // A key update to answer, say.
            self.flush(until)?;
            if self.pull(until)?.is_none() {
                return Ok(Got::Nothing);
            }
        }
    }

    fn send(&mut self, pieces: &[&[u8]], until: Instant) -> Result<bool, Fault> {
        for piece in pieces {
            let mut rest = *piece;
            while !rest.is_empty() {
                // At most the session's own buffer (64 KiB) is taken.
                let count = self
                    .connection
                    .writer()
                    .write(rest)
                    .map_err(|e| failed(&e))?;
                rest = &rest[count..];
                if (count == 0 || !rest.is_empty()) && !self.flush(until)? {
                    return Ok(false);
                }
            }
        }
        self.flush(until)
    }

    fn finish(&mut self) {
        self.connection.send_close_notify();
        // `finish` doesn't wait; a moment, so that the last record goes.
        let _ = self.flush(Instant::now() + Duration::from_millis(100));
        let _ = self.socket.shutdown(std::net::Shutdown::Write);
    }
}
