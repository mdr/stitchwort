//! `Net.real` on each runner that has sockets (docs/proposals/net.md §6):
//! `net/serve.sw` listens on 127.0.0.1 at a port the system picks, and
//! these tests are its callers, friendly and hostile. The friendly session
//! is also played by `Net.scripted`, and the two must print the same. Node
//! refuses in the ordinary words.

use std::io::{BufRead, BufReader, Read, Write};
use std::net::{Shutdown, TcpStream};
use std::path::Path;
use std::process::{Child, Command, Stdio};
use std::sync::mpsc::{Receiver, channel};
use std::time::Duration;

use super::build::{CACHE, checked, have_cc, run_with_input, runtime_library, text, work_dir};

const SERVE: &str = include_str!("net/serve.sw");

/// The longest any one step of a session may take: far more than the
/// program's own limits, so a failure is a wrong answer, not this running
/// out.
const PATIENCE: Duration = Duration::from_secs(60);

/// What `serve.sw checks` prints, wherever there are sockets.
const CHECKS_SAY: &str = "a listener as a socket: Stale
made up, 0: Stale
made up, 1024: Stale
made up, 1025: Stale
the same port again: PortInUse
a listener that has stopped: Stale
the port once it is given back: listening
the wrong shape: Other: `net.listen` was given an argument of the wrong shape
the wrong shape: Other: `net.send` was given an argument of the wrong shape
a listener closed as a socket: PortInUse
";

/// A fresh folder holding the program.
fn sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    std::fs::write(dir.join("serve.sw"), SERVE).expect("write the source");
    dir
}

/// A fresh folder holding the guide's service (docs/guide/examples/quotes.sw)
/// as the program, on a port the system picks: `Http.serve` says which.
fn service_sources(name: &str) -> std::path::PathBuf {
    let quotes = include_str!("../../../../docs/guide/examples/quotes.sw");
    let anywhere = quotes.replace("Http.serve (port := port ())", "Http.serve (port := 0)");
    assert_ne!(quotes, anywhere, "the service's `main` has changed");
    let dir = work_dir(name);
    std::fs::write(dir.join("serve.sw"), anywhere).expect("write the source");
    dir
}

/// One request to the service, and everything it sent back before it
/// closed the connection.
fn asked(server: &Server, request: &str) -> String {
    let mut caller = server.call();
    caller.write_all(request.as_bytes()).expect("write");
    let mut answer = String::new();
    caller.read_to_string(&mut answer).expect("read the answer");
    answer
}

/// An answer without its `date` line, which says when it was sent, after
/// checking that it has exactly one, in HTTP's form
/// (`date: Sun, 06 Nov 1994 08:49:37 GMT`).
fn undated(how: &str, answer: &str) -> String {
    let dates: Vec<&str> = answer
        .split("\r\n")
        .filter(|line| line.starts_with("date: "))
        .collect();
    assert!(
        dates.len() == 1
            && dates[0].len() == "date: Sun, 06 Nov 1994 08:49:37 GMT".len()
            && dates[0].ends_with(" GMT"),
        "{how}: one date line, in HTTP's form: {answer:?}"
    );
    answer.replacen(&format!("{}\r\n", dates[0]), "", 1)
}

/// `Http.serve` on real sockets: an answer, a body read and answered, a
/// refusal of the service's and one of the reader's, each on a connection
/// of its own, and the service still there afterwards.
fn service(how: &str, start: Start) {
    let server = Server::start_saying(how, start(""), "listening on 127.0.0.1:");
    let json = "content-type: application/json\r\n";
    assert_eq!(
        undated(
            how,
            &asked(&server, "GET /zones/3 HTTP/1.1\r\nHost: a\r\n\r\n")
        ),
        format!(
            "HTTP/1.1 200 OK\r\n{json}content-length: 62\r\nconnection: close\r\n\r\n{}",
            r#"{"name":"Offshore","pencePer100g":15,"grams":1000,"pence":400}"#
        ),
        "{how}"
    );
    let body = r#"{"postcode":"IV27 4AA","grams":1000}"#;
    let post = format!(
        "POST /quotes HTTP/1.1\r\nHost: a\r\nContent-Type: application/json\r\nContent-Length: {}\r\n\r\n{body}",
        body.len()
    );
    assert_eq!(
        undated(how, &asked(&server, &post)),
        format!(
            "HTTP/1.1 200 OK\r\n{json}content-length: 13\r\nconnection: close\r\n\r\n{}",
            r#"{"pence":320}"#
        ),
        "{how}"
    );
    let refused = asked(&server, "GET /zones/9 HTTP/1.1\r\nHost: a\r\n\r\n");
    assert!(
        refused.starts_with("HTTP/1.1 404 Not Found\r\n") && refused.contains("no_such_zone"),
        "{how}: {refused}"
    );
    let unreadable = asked(&server, "GET /zones/3 HTTP/1.1\r\n\r\n");
    assert!(
        unreadable.starts_with("HTTP/1.1 400 Bad Request\r\n"),
        "{how}: {unreadable}"
    );
    // Twenty in turn, each on its own connection.
    for _ in 0..20 {
        let again = asked(&server, "GET /zones/1 HTTP/1.1\r\nHost: a\r\n\r\n");
        assert!(
            again.ends_with(r#"{"name":"Mainland","pencePer100g":4,"grams":1000,"pence":290}"#),
            "{how}: {again}"
        );
    }
}

/// A way to run the program with one argument.
type Start<'a> = &'a dyn Fn(&str) -> Command;

/// `stitchwort run FLAGS serve.sw -- MODE` in `dir`, the program checked
/// already: the clocks here are for what it does.
fn run(dir: &Path, flags: &[&str], mode: &str) -> Command {
    checked(dir, "serve.sw", CACHE);
    let mut args = flags.to_vec();
    args.extend_from_slice(&["--cache-dir", CACHE, "serve.sw", "--", mode]);
    let mut command = crate::common::cli_with("run", &args);
    command
        .current_dir(dir)
        .env("STITCHWORT_RUNTIME", runtime_library());
    command
}

/// Builds the program in `dir` with `flags`, once.
fn build(dir: &Path, flags: &[&str]) {
    let mut args = vec!["serve.sw"];
    args.extend_from_slice(flags);
    args.extend_from_slice(&["--cache-dir", CACHE, "-o", "program"]);
    let mut command = crate::common::cli_with("build", &args);
    command
        .current_dir(dir)
        .env("STITCHWORT_RUNTIME", runtime_library());
    let built = run_with_input(command, b"");
    assert!(
        built.status.success(),
        "build {flags:?}: {}",
        text(&built.stderr)
    );
}

/// The built program in `dir`, with `mode`.
fn built(dir: &Path, mode: &str) -> Command {
    let mut command = Command::new(dir.join("program"));
    command.current_dir(dir).arg(mode);
    command
}

/// The program, serving: its port, and the lines it prints as they come.
struct Server {
    child: Child,
    lines: Receiver<String>,
    /// Gives the whole of its error stream once it has ended.
    errors: Option<std::thread::JoinHandle<String>>,
    port: u16,
}

impl Server {
    fn start(how: &str, command: Command) -> Server {
        Server::start_saying(how, command, "port ")
    }

    /// Starts a program whose first line is `before` and then its port.
    fn start_saying(how: &str, mut command: Command, before: &str) -> Server {
        let mut child = command
            .stdin(Stdio::null())
            .stdout(Stdio::piped())
            .stderr(Stdio::piped())
            .spawn()
            .expect("start the program");
        // Kept for [`Server::said_wrong`], and shown with a failed test.
        let mut stderr = child.stderr.take().expect("stderr");
        let errors = std::thread::spawn(move || {
            let mut said = Vec::new();
            let _ = stderr.read_to_end(&mut said);
            let said = String::from_utf8_lossy(&said).into_owned();
            eprint!("{said}");
            said
        });
        let stdout = BufReader::new(child.stdout.take().expect("stdout"));
        let (send, lines) = channel();
        std::thread::spawn(move || {
            for line in stdout.lines().map_while(Result::ok) {
                if send.send(line).is_err() {
                    break;
                }
            }
        });
        let mut server = Server {
            child,
            lines,
            errors: Some(errors),
            port: 0,
        };
        let first = server.line(how);
        server.port = first
            .strip_prefix(before)
            .and_then(|port| port.parse().ok())
            .unwrap_or_else(|| panic!("{how}: not a port: {first}"));
        server
    }

    /// The next line the program prints: it writes its output out before
    /// each wait, so a caller's line is here once the next `accept` starts.
    fn line(&mut self, how: &str) -> String {
        self.lines
            .recv_timeout(PATIENCE)
            .unwrap_or_else(|_| panic!("{how}: the program printed nothing more"))
    }

    fn call(&self) -> TcpStream {
        let caller = TcpStream::connect(("127.0.0.1", self.port)).expect("connect");
        caller
            .set_read_timeout(Some(PATIENCE))
            .expect("a read limit");
        caller
            .set_write_timeout(Some(PATIENCE))
            .expect("a write limit");
        caller
    }

    /// The program has ended well, has printed nothing more, and nothing
    /// listens on its port.
    fn ended(mut self, how: &str) {
        let status = self.child.wait().expect("wait for the program");
        assert!(status.success(), "{how}: {status}");
        assert_eq!(self.lines.recv_timeout(PATIENCE).ok(), None, "{how}");
        assert!(
            TcpStream::connect(("127.0.0.1", self.port)).is_err(),
            "{how}: the port still answers"
        );
    }

    /// The service has said that it stopped, and then as [`Server::ended`].
    fn stopped(mut self, how: &str) {
        assert_eq!(self.line(how), "stopped", "{how}");
        self.ended(how);
    }

    /// Sends the program SIGTERM, as `docker stop` and `kill` do.
    fn ask_to_stop(&self) {
        use nix::sys::signal::{Signal, kill};
        let pid = nix::unistd::Pid::from_raw(self.child.id().cast_signed());
        kill(pid, Signal::SIGTERM).expect("signal the program");
    }

    /// Everything the program writes to its error stream, waiting for its end.
    fn said_wrong(&mut self) -> String {
        let errors = self.errors.take().expect("asked for once");
        errors.join().expect("the reader of the error stream")
    }

    /// Waits for the program to end by SIGTERM, as it does when it isn't
    /// stopping cleanly, and says how long that took from `since`.
    fn ended_by_the_signal(mut self, how: &str, since: std::time::Instant) -> Duration {
        use std::os::unix::process::ExitStatusExt;
        let status = self.child.wait().expect("wait for the program");
        let took = since.elapsed();
        assert_eq!(status.signal(), Some(15), "{how}: {status}");
        took
    }
}

impl Drop for Server {
    /// A test that fails mustn't leave the program serving.
    fn drop(&mut self) {
        let _ = self.child.kill();
        let _ = self.child.wait();
    }
}

/// Says `words` and waits for them to come back.
fn echoed(how: &str, caller: &mut TcpStream, words: &[u8]) {
    caller.write_all(words).expect("write");
    let mut back = vec![0; words.len()];
    caller.read_exact(&mut back).expect("read the echo");
    assert_eq!(back, words, "{how}");
}

/// Reads to the end of what the program sent. A connection the program
/// closed without reading everything may end in a reset instead, which is
/// as closed.
fn to_the_end(caller: &mut TcpStream) -> Vec<u8> {
    let mut rest = Vec::new();
    let _ = caller.read_to_end(&mut rest);
    rest
}

/// The friendly session, the one `serve.sw scripted` plays against the
/// fake: a caller who says two things and hangs up, one who says one thing
/// and goes silent, and one who is reset. Twice over, the echo comes back.
fn friendly(how: &str, start: Start) {
    let mut server = Server::start(how, start("real"));
    let mut said = Vec::new();

    let mut caller = server.call();
    echoed(how, &mut caller, b"hello");
    echoed(how, &mut caller, b" there");
    drop(caller);
    said.push(server.line(how));

    let mut caller = server.call();
    echoed(how, &mut caller, b"x");
    said.push(server.line(how));
    // The program hung up on the silent caller.
    assert_eq!(to_the_end(&mut caller), b"", "{how}");

    // Closing with the echo unread resets the connection.
    let mut caller = server.call();
    caller.write_all(b"a").expect("write");
    std::thread::sleep(Duration::from_millis(300));
    drop(caller);
    said.push(server.line(how));
    server.ended(how);

    assert_eq!(
        said,
        [
            "closed after 11 bytes; then Stale",
            "timed out after 1 bytes; then Stale",
            "receive: PeerGone after 1 bytes; then Stale",
        ],
        "{how}"
    );
    let scripted = run_with_input(start("scripted"), b"");
    assert!(
        scripted.status.success(),
        "{how}: {}",
        text(&scripted.stderr)
    );
    let fake = text(&scripted.stdout);
    let fake: Vec<&str> = fake.lines().collect();
    assert_eq!(fake[0], "port 0", "{how}");
    assert_eq!(fake[1..], said, "{how}: the fake and the real disagree");
}

/// What must be refused, asked for by the program itself.
fn checks(how: &str, start: Start) {
    let ran = run_with_input(start("checks"), b"");
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    assert_eq!(text(&ran.stdout), CHECKS_SAY, "{how}");
}

/// Callers who behave badly, each followed by one who is served.
fn hostile(how: &str, start: Start) {
    let mut server = Server::start(how, start("hostile"));
    let served = |server: &mut Server| {
        let mut caller = server.call();
        echoed(how, &mut caller, b"next");
        drop(caller);
        assert_eq!(
            server.line(how),
            "closed after 4 bytes; then Stale",
            "{how}"
        );
    };
    // `P` has the program pour bytes at the caller until a send fails.
    let pour = vec![b'P'; 60_000];

    // Says nothing at all.
    let silent = server.call();
    assert_eq!(
        server.line(how),
        "timed out after 0 bytes; then Stale",
        "{how}"
    );
    drop(silent);
    served(&mut server);

    // Never reads.
    let mut deaf = server.call();
    deaf.write_all(&pour).expect("write");
    assert_eq!(server.line(how), "send: TooSlow; then Stale", "{how}");
    drop(deaf);
    served(&mut server);

    // Resets while the program is sending: no signal ends the program,
    // and the next caller is served.
    let mut rude = server.call();
    rude.write_all(&pour).expect("write");
    std::thread::sleep(Duration::from_millis(300));
    drop(rude);
    assert_eq!(server.line(how), "send: PeerGone; then Stale", "{how}");
    served(&mut server);

    // `F`: the caller sends far more than the program reads before it
    // answers, and still gets the whole answer, because the program
    // finishes, reads to the end, and only then closes.
    let mut caller = server.call();
    let request = vec![b'F'; 300_000];
    caller.write_all(&request).expect("write");
    caller.shutdown(Shutdown::Write).expect("shutdown");
    let mut answer = Vec::new();
    caller.read_to_end(&mut answer).expect("read to the end");
    assert!(
        !answer.is_empty() && answer.iter().all(|byte| *byte == b'F'),
        "{how}: {} bytes",
        answer.len()
    );
    let unread = request.len() - answer.len();
    assert_eq!(
        server.line(how),
        format!("finished, and read {unread} more bytes to the end; then Stale"),
        "{how}"
    );
    served(&mut server);

    // `Q`: the program ends with this caller and the listener open, and
    // both are closed for it.
    let mut left = server.call();
    left.write_all(b"Q").expect("write");
    assert_eq!(
        server.line(how),
        "leaving a caller and the listener open",
        "{how}"
    );
    assert_eq!(to_the_end(&mut left), b"", "{how}");
    server.ended(how);
}

#[test]
fn sockets_on_the_machine() {
    let dir = sources("net-machine");
    let start = |mode: &str| run(&dir, &[], mode);
    friendly("run", &start);
    checks("run", &start);
    hostile("run", &start);
}

/// Not the hostile callers: there a `Bytes` is a list of records, and the
/// pouring takes long.
#[test]
fn sockets_on_the_reference_runner() {
    let dir = sources("net-reference");
    let start = |mode: &str| run(&dir, &["--reference"], mode);
    friendly("run --reference", &start);
    checks("run --reference", &start);
}

#[test]
fn node_has_no_sockets_and_says_so() {
    let dir = sources("net-js");
    for mode in ["real", "checks"] {
        let ran = run_with_input(run(&dir, &["--js"], mode), b"");
        assert!(!ran.status.success(), "{mode}");
        assert_eq!(text(&ran.stdout), "", "{mode}");
        let said = text(&ran.stderr);
        // Refused before anything runs, as a program that reads files is.
        assert!(
            said.contains("[E-JS-HOST]") && said.contains("calls the host operation `net."),
            "{mode}: {said}"
        );
    }
}

const CONNECT: &str = include_str!("net/connect.sw");

/// What `connect.sw` prints, wherever there are sockets.
const CONNECT_SAYS: &str =
    "127.0.0.1: connected; heard ping, then pong, then closed; once closed, Stale
localhost: connected; heard ping, then pong, then closed; once closed, Stale
no time: TimedOut
no time, by name, forty times: 40 TimedOut
localhost: connected; heard ping, then pong, then closed; once closed, Stale
nobody listening: Refused
no such name: NoSuchName
not a port: Other: 65536 is not a port: the largest is 65535
the wrong shape: Other: `net.connect` was given an argument of the wrong shape
";

/// A fresh folder holding `connect.sw` as the program.
fn connect_sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    std::fs::write(dir.join("serve.sw"), CONNECT).expect("write the source");
    dir
}

/// `connect.sw` connects to itself and is refused what it should be. It
/// reaches no other machine: `nowhere.invalid` is no name anywhere (RFC
/// 2606), so a resolver says so without asking further, and a machine with
/// no resolver says the same. Only a resolver that is set but never
/// answers could outlast the program's 30 seconds; then that line says
/// `TimedOut`, which is accepted here and said.
fn connecting(how: &str, start: Start) {
    let ran = run_with_input(start("real"), b"");
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    let mut said = text(&ran.stdout);
    if said.contains("no such name: TimedOut\n") {
        eprintln!(
            "{how}: the lookup of `nowhere.invalid` outlasted its limit: no resolver answered"
        );
        said = said.replace("no such name: TimedOut\n", "no such name: NoSuchName\n");
    }
    assert_eq!(said, CONNECT_SAYS, "{how}");
}

#[test]
fn connecting_on_the_machine() {
    let dir = connect_sources("net-connect-machine");
    connecting("run", &|mode: &str| run(&dir, &[], mode));
}

#[test]
fn connecting_on_the_reference_runner() {
    let dir = connect_sources("net-connect-reference");
    connecting("run --reference", &|mode: &str| {
        run(&dir, &["--reference"], mode)
    });
}

#[test]
fn node_can_t_connect_and_says_so() {
    let dir = connect_sources("net-connect-js");
    let ran = run_with_input(run(&dir, &["--js"], "real"), b"");
    assert!(!ran.status.success());
    assert_eq!(text(&ran.stdout), "");
    let said = text(&ran.stderr);
    // The label names one operation of one definition; the note lists every
    // one the program reaches, connect among them.
    assert!(
        said.contains("[E-JS-HOST]")
            && said.contains("calls the host operation `net.")
            && said.contains("host operations Node has no code for: ")
            && said.contains("`net.connect`"),
        "{said}"
    );
}

#[test]
fn connecting_in_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = connect_sources("net-connect-build");
    build(&dir, &[]);
    connecting("build", &|mode: &str| built(&dir, mode));
}

#[cfg(feature = "native")]
#[test]
fn connecting_in_native_code() {
    if !have_cc() {
        return;
    }
    let dir = connect_sources("net-connect-native");
    connecting("run --native", &|mode: &str| run(&dir, &["--native"], mode));
    build(&dir, &["--native"]);
    connecting("build --native", &|mode: &str| built(&dir, mode));
}

#[cfg(feature = "native")]
#[test]
fn connecting_in_optimized_native_code() {
    if !super::optimize::have_clang() {
        return;
    }
    let dir = connect_sources("net-connect-optimize");
    build(&dir, &["--optimize"]);
    connecting("build --optimize", &|mode: &str| built(&dir, mode));
}

#[test]
fn sockets_in_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = sources("net-build");
    build(&dir, &[]);
    let start = |mode: &str| built(&dir, mode);
    friendly("build", &start);
    checks("build", &start);
    hostile("build", &start);
}

#[cfg(feature = "native")]
#[test]
fn sockets_in_native_code() {
    if !have_cc() {
        return;
    }
    let dir = sources("net-native");
    let start = |mode: &str| run(&dir, &["--native"], mode);
    friendly("run --native", &start);
    checks("run --native", &start);
    hostile("run --native", &start);
    build(&dir, &["--native"]);
    let start = |mode: &str| built(&dir, mode);
    friendly("build --native", &start);
    checks("build --native", &start);
    hostile("build --native", &start);
}

#[test]
fn the_first_service_answers_on_the_machine() {
    let dir = service_sources("net-service-machine");
    service("run", &|mode: &str| run(&dir, &[], mode));
}

/// One Stitchwort service calls another over real sockets: the guide's shop
/// (docs/guide/examples/shop.sw) asks the guide's parcel service for a
/// price. Then the parcel service is stopped, and the shop, still serving,
/// says that it has no price and logs why.
#[test]
fn a_service_calls_another_over_http() {
    let how = "run";
    let parcels_dir = service_sources("net-shop-parcels");
    let parcels = Server::start_saying(how, run(&parcels_dir, &[], ""), "listening on 127.0.0.1:");
    let shop_dir = work_dir("net-shop");
    std::fs::write(
        shop_dir.join("serve.sw"),
        include_str!("../../../../docs/guide/examples/shop.sw"),
    )
    .expect("write the source");
    let mut command = run(&shop_dir, &[], "");
    command
        .env("PORT", "0")
        .env("PARCELS_URL", format!("http://127.0.0.1:{}", parcels.port));
    let mut shop = Server::start_saying(how, command, "listening on 127.0.0.1:");

    let request = |postcode: &str| format!("GET /delivery/{postcode} HTTP/1.1\r\nHost: a\r\n\r\n");
    let priced = asked(&shop, &request("IV27"));
    assert!(
        priced.starts_with("HTTP/1.1 200 OK\r\n")
            && priced.ends_with(r#"{"postcode":"IV27","pence":320}"#),
        "{priced}"
    );
    let refused = asked(&shop, &request("ROCKALL"));
    assert!(
        refused.starts_with("HTTP/1.1 422 ") && refused.contains("no_delivery"),
        "{refused}"
    );

    let port = parcels.port;
    parcels.ask_to_stop();
    parcels.stopped(how);
    let down = asked(&shop, &request("IV27"));
    assert!(
        down.starts_with("HTTP/1.1 503 ") && !down.contains("refused"),
        "{down}"
    );
    assert_eq!(
        shop.line(how),
        format!(
            "503 GET /delivery/IV27: no_price: POST http://127.0.0.1:{port}/quotes: not sent: connection refused"
        )
    );
    shop.ask_to_stop();
    shop.stopped(how);
}

#[test]
fn the_first_service_answers_as_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = service_sources("net-service-build");
    build(&dir, &[]);
    service("build", &|mode: &str| built(&dir, mode));
}

#[cfg(feature = "native")]
#[test]
fn the_first_service_answers_in_native_code() {
    if !have_cc() {
        return;
    }
    let dir = service_sources("net-service-native");
    service("run --native", &|mode: &str| run(&dir, &["--native"], mode));
}

/// How long the service of [`stopping_sources`] has to stop cleanly: enough
/// to build its 8 MB answer, over a second on a busy machine, and still have
/// half the limit to spare.
const STOP_TIME: Duration = Duration::from_secs(6);

/// The guide's service again, with [`STOP_TIME`] in place of 8 seconds,
/// and a route whose answer is larger than a connection holds unread.
fn stopping_sources(name: &str) -> std::path::PathBuf {
    let quotes = include_str!("../../../../docs/guide/examples/quotes.sw");
    let quick = quotes.replace(
        "Http.serve (port := port ()) routes",
        "Http.serve (port := 0) [Route.fixed Get (Path.from \"big\") (() => Http.ok (Text.repeat \"x\" 8000000)), ..routes] (settings := { stopTime = Std.Duration.ofSeconds 6 })",
    );
    assert_ne!(quotes, quick, "the service's `main` has changed");
    let dir = work_dir(name);
    std::fs::write(dir.join("serve.sw"), quick).expect("write the source");
    dir
}

const ZONE: &str = "GET /zones/3 HTTP/1.1\r\nHost: a\r\n\r\n";
const BIG: &str = "GET /big HTTP/1.1\r\nHost: a\r\n\r\n";
const ZONE_ANSWER: &str = r#"{"name":"Offshore","pencePer100g":15,"grams":1000,"pence":400}"#;

/// A clean stop (docs/proposals/running-a-service.md §3.2), with a real
/// SIGTERM each time, sent to the program this test started.
fn stopping(how: &str, start: Start) {
    let begin = || Server::start_saying(how, start(""), "listening on 127.0.0.1:");
    // What ends a clean stop well within the limit.
    let soon = STOP_TIME - Duration::from_millis(500);

    // Idle, waiting for a caller: it returns at once, with status 0.
    let server = begin();
    assert!(asked(&server, ZONE).ends_with(ZONE_ANSWER), "{how}");
    let since = std::time::Instant::now();
    server.ask_to_stop();
    server.stopped(how);
    assert!(since.elapsed() < soon, "{how}: idle, {:?}", since.elapsed());

    // In the middle of a request that arrives slowly: the request is
    // finished and answered whole, nobody else gets in, status 0.
    let server = begin();
    let (first, rest) = ZONE.split_at(10);
    let mut caller = server.call();
    caller.write_all(first.as_bytes()).expect("write");
    std::thread::sleep(Duration::from_millis(200));
    let since = std::time::Instant::now();
    server.ask_to_stop();
    std::thread::sleep(Duration::from_millis(400));
    caller.write_all(rest.as_bytes()).expect("write");
    let mut answer = String::new();
    caller.read_to_string(&mut answer).expect("read the answer");
    assert!(
        answer.starts_with("HTTP/1.1 200 OK\r\n") && answer.ends_with(ZONE_ANSWER),
        "{how}: {answer}"
    );
    server.stopped(how);
    assert!(
        since.elapsed() < soon,
        "{how}: mid-request, {:?}",
        since.elapsed()
    );

    // Answered, but the caller goes on sending: the drain after the
    // answer is a second at most, so the stop is clean.
    let server = begin();
    let mut caller = server.call();
    caller.write_all(ZONE.as_bytes()).expect("write");
    // Time for the program to accept the caller: one still waiting to be
    // accepted when the signal comes is, rightly, never served.
    std::thread::sleep(Duration::from_millis(200));
    let since = std::time::Instant::now();
    server.ask_to_stop();
    // The answer is read as it comes, not after the chatter: once the
    // program gives up draining and closes, the bytes it hasn't read make
    // that a reset, and macOS then throws away what the caller has received
    // and not yet read (Linux hands it over first).
    let mut reader = caller.try_clone().expect("a second handle");
    let chatter = std::thread::spawn(move || to_the_end(&mut reader));
    let talker = std::thread::spawn(move || {
        for _ in 0..40 {
            if caller.write_all(b"x").is_err() {
                break;
            }
            std::thread::sleep(Duration::from_millis(50));
        }
    });
    server.stopped(how);
    assert!(
        since.elapsed() < soon,
        "{how}: draining, {:?}",
        since.elapsed()
    );
    let answer = String::from_utf8_lossy(&chatter.join().expect("the caller")).into_owned();
    assert!(answer.ends_with(ZONE_ANSWER), "{how}: {answer}");
    talker.join().expect("the caller's chatter");

    // A caller who trickles a request that never ends can't hold the stop
    // past the limit: once asked to stop, the request has a quarter of
    // the limit more to arrive, then it is answered 408 and the program
    // ends well. The answer is read as it comes, as above.
    let server = begin();
    let mut caller = server.call();
    caller.write_all(b"GET /zo").expect("write");
    let mut reader = caller.try_clone().expect("a second handle");
    let answer = std::thread::spawn(move || to_the_end(&mut reader));
    let trickle = std::thread::spawn(move || {
        while caller.write_all(b"n").is_ok() {
            std::thread::sleep(Duration::from_millis(100));
        }
    });
    std::thread::sleep(Duration::from_millis(200));
    let since = std::time::Instant::now();
    server.ask_to_stop();
    server.stopped(how);
    assert!(
        since.elapsed() < STOP_TIME,
        "{how}: trickling, {:?}",
        since.elapsed()
    );
    let answer = String::from_utf8_lossy(&answer.join().expect("the caller")).into_owned();
    assert!(
        answer.starts_with("HTTP/1.1 408 Request Timeout\r\n"),
        "{how}: {answer}"
    );
    trickle.join().expect("the caller's trickle");

    // A caller who asks for a large answer and never reads it: asked to
    // stop while the request is still arriving, the service gives the
    // answer what is left of half the limit, not its ten seconds, leaves
    // the caller and ends well. Timed from the answer's first byte, since a
    // busy machine can take most of the limit to build the answer; a
    // quarter of the limit more is for the program to end in.
    let server = begin();
    let (first, rest) = BIG.split_at(10);
    let mut caller = server.call();
    caller.write_all(first.as_bytes()).expect("write");
    std::thread::sleep(Duration::from_millis(200));
    server.ask_to_stop();
    std::thread::sleep(Duration::from_millis(300));
    caller.write_all(rest.as_bytes()).expect("write");
    assert_eq!(caller.peek(&mut [0]).expect("the answer begins"), 1);
    let since = std::time::Instant::now();
    server.stopped(how);
    assert!(
        since.elapsed() < STOP_TIME * 3 / 4,
        "{how}: not taking the answer, {:?}",
        since.elapsed()
    );
    drop(caller);

    // Asked twice: the second ends it at once, request in hand or not.
    let server = begin();
    let mut caller = server.call();
    caller.write_all(first.as_bytes()).expect("write");
    std::thread::sleep(Duration::from_millis(200));
    let since = std::time::Instant::now();
    server.ask_to_stop();
    std::thread::sleep(Duration::from_millis(300));
    server.ask_to_stop();
    let took = server.ended_by_the_signal(how, since);
    assert!(took < soon, "{how}: twice, {took:?}");
    assert_eq!(to_the_end(&mut caller), b"", "{how}");
}

/// A program that never asked for a clean stop is ended at once by the
/// signal, as before: here, the server of `serve.sw`, which is `Net.real`
/// with a loop of its own.
fn not_asked(how: &str, start: Start) {
    let server = Server::start(how, start("hostile"));
    let since = std::time::Instant::now();
    server.ask_to_stop();
    let took = server.ended_by_the_signal(how, since);
    assert!(took < Duration::from_secs(2), "{how}: {took:?}");
}

#[test]
fn a_service_stops_cleanly_on_the_machine() {
    let dir = stopping_sources("net-stop-machine");
    stopping("run", &|mode: &str| run(&dir, &[], mode));
    let dir = sources("net-stop-not-asked");
    not_asked("run", &|mode: &str| run(&dir, &[], mode));
}

#[test]
fn a_service_stops_cleanly_as_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = stopping_sources("net-stop-build");
    build(&dir, &[]);
    stopping("build", &|mode: &str| built(&dir, mode));
    let dir = sources("net-stop-build-not-asked");
    build(&dir, &[]);
    not_asked("build", &|mode: &str| built(&dir, mode));
}

#[cfg(feature = "native")]
#[test]
fn a_service_stops_cleanly_in_native_code() {
    if !have_cc() {
        return;
    }
    let dir = stopping_sources("net-stop-native");
    stopping("run --native", &|mode: &str| run(&dir, &["--native"], mode));
}

/// The `stopTime` of `stop.sw`, and what it gives `Net.stopCleanly`.
const SHORT_STOP: Duration = Duration::from_secs(3);

/// A fresh folder holding `stop.sw` as the program.
fn stop_sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    std::fs::write(dir.join("serve.sw"), include_str!("net/stop.sw")).expect("write the source");
    dir
}

/// A send already under way when the stop is asked for (docs/proposals/net.md
/// §3): to a caller who takes none of it, it ends when the stop is due, not
/// after its own 10 seconds, so the service ends well; to one who starts to
/// read a second after the signal, it is finished. That one's service has a
/// minute to stop, not [`SHORT_STOP`]: how fast 48 MB are read on a busy
/// machine isn't what is tested.
fn sending_at_a_stop(how: &str, start: Start) {
    let begin = |mode: &str| {
        let server = Server::start_saying(how, start(mode), "listening on 127.0.0.1:");
        let mut caller = server.call();
        caller.write_all(BIG.as_bytes()).expect("write");
        // The answer has begun, and is more than a connection holds.
        let mut first = [0];
        caller.read_exact(&mut first).expect("the first byte");
        (server, caller)
    };
    let (slow, mut late) = begin("patient");
    let (deaf, unread) = begin("routes");
    std::thread::sleep(Duration::from_millis(200));
    let since = std::time::Instant::now();
    deaf.ask_to_stop();
    slow.ask_to_stop();

    let reader = std::thread::spawn(move || {
        std::thread::sleep(Duration::from_secs(1));
        // Hung up at the end, so that the service has nothing more to wait for.
        to_the_end(&mut late)
    });

    deaf.stopped(how);
    let took = since.elapsed();
    assert!(took >= SHORT_STOP, "{how}: given up on early, {took:?}");
    assert!(took < Duration::from_secs(9), "{how}: {took:?}");
    drop(unread);

    let rest = reader.join().expect("read the answer");
    let xs = rest.iter().rev().take_while(|byte| **byte == b'x').count();
    assert_eq!(xs, 48_000_000, "{how}: the answer read late");
    slow.stopped(how);
}

#[test]
fn a_send_under_way_at_a_stop_ends_with_it_on_the_machine() {
    let dir = stop_sources("net-stop-sending");
    sending_at_a_stop("run", &|mode: &str| run(&dir, &[], mode));
}

#[test]
fn a_send_under_way_at_a_stop_ends_with_it_as_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = stop_sources("net-stop-sending-build");
    build(&dir, &[]);
    sending_at_a_stop("build", &|mode: &str| built(&dir, mode));
}

#[cfg(feature = "native")]
#[test]
fn a_send_under_way_at_a_stop_ends_with_it_in_native_code() {
    if !have_cc() {
        return;
    }
    let dir = stop_sources("net-stop-sending-native");
    sending_at_a_stop("run --native", &|mode: &str| run(&dir, &["--native"], mode));
}

/// A handler that computes past `stopTime`: the program is ended by the
/// signal when that is up, and its error stream says which request it was
/// answering: `Http.serve` by the route, `Http.serveWith` by the method and
/// the path, encoded and without the query.
fn computing_at_a_stop(how: &str, start: Start) {
    let begin = |mode: &str, request: &str| {
        let server = Server::start_saying(how, start(mode), "listening on 127.0.0.1:");
        let mut caller = server.call();
        caller.write_all(request.as_bytes()).expect("write");
        (server, caller)
    };
    // The count is far more than the time allows, on any runner.
    let (mut routes, _one) = begin(
        "routes",
        "GET /busy/1000000000000 HTTP/1.1\r\nHost: a\r\n\r\n",
    );
    let (mut function, _two) = begin(
        "function",
        "GET /busy/1000000000000/x:%20ended%E2%80%AE?token=abc HTTP/1.1\r\nHost: a\r\n\r\n",
    );
    // Time for each to accept its caller and be in the handler.
    std::thread::sleep(Duration::from_secs(1));
    let since = std::time::Instant::now();
    routes.ask_to_stop();
    function.ask_to_stop();
    assert_eq!(
        routes.said_wrong(),
        "asked to stop 3s ago, and still answering GET /busy/{count: Nat}: ended\n",
        "{how}"
    );
    assert_eq!(
        function.said_wrong(),
        "asked to stop 3s ago, and still answering GET /busy/1000000000000/x:%20ended%E2%80%AE: ended\n",
        "{how}"
    );
    for server in [routes, function] {
        let took = server.ended_by_the_signal(how, since);
        assert!(took >= SHORT_STOP, "{how}: ended early, {took:?}");
    }
}

#[test]
fn a_handler_running_past_the_stop_is_named_on_the_machine() {
    let dir = stop_sources("net-stop-computing");
    computing_at_a_stop("run", &|mode: &str| run(&dir, &[], mode));
}

#[test]
fn a_handler_running_past_the_stop_is_named_by_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = stop_sources("net-stop-computing-build");
    build(&dir, &[]);
    computing_at_a_stop("build", &|mode: &str| built(&dir, mode));
}

/// A listener on 127.0.0.1 that answers nobody, and the callers that fill
/// its queue: nothing accepts from it, so once the queue is full the next
/// connection is left waiting. `None`, with a line saying so, if this
/// process may not open enough descriptors to fill it.
fn answers_nobody() -> Option<(std::net::TcpListener, Vec<TcpStream>)> {
    let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).expect("a listener");
    let address = listener.local_addr().expect("its address");
    let mut held = Vec::new();
    for _ in 0..600 {
        match TcpStream::connect_timeout(&address, Duration::from_millis(250)) {
            Ok(caller) => held.push(caller),
            Err(error) if error.kind() == std::io::ErrorKind::TimedOut => {
                return Some((listener, held));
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

/// A stop asked for while a `connect` waits for an answer that never comes
/// (docs/proposals/net.md §10). A program that never asked for a clean stop
/// is ended at once. In one that did, the connect goes on to its own limit
/// or the stop's, whichever is sooner, and the program ends well after
/// either. (SW-8175: it kept to its own, so the program was ended in the
/// middle of it.)
fn connecting_at_a_stop(how: &str, start: Start) {
    let Some((listener, _held)) = answers_nobody() else {
        return;
    };
    let port = listener.local_addr().expect("its address").port();
    let begin = |millis: &str, heeding: &[&str]| {
        let mut command = start("connect");
        command.arg(port.to_string()).arg(millis).args(heeding);
        Server::start_saying(how, command, "connecting to ")
    };
    let unheeding = begin("60000", &[]);
    let mut long = begin("60000", &["heeding"]);
    let mut short = begin("2000", &["heeding"]);
    std::thread::sleep(Duration::from_millis(300));
    let since = std::time::Instant::now();
    unheeding.ask_to_stop();
    long.ask_to_stop();
    short.ask_to_stop();

    let took = unheeding.ended_by_the_signal(how, since);
    assert!(took < SHORT_STOP, "{how}: never asked to be, {took:?}");
    for server in [&mut short, &mut long] {
        assert_eq!(server.line(how), "timed out", "{how}");
        let status = server.child.wait().expect("wait for the program");
        assert!(status.success(), "{how}: {status}");
    }
    let took = since.elapsed();
    assert!(took >= SHORT_STOP, "{how}: given up on early, {took:?}");
    assert!(took < Duration::from_secs(20), "{how}: {took:?}");
}

#[test]
fn a_stop_during_a_connect_that_hangs_on_the_machine() {
    let dir = stop_sources("net-stop-connecting");
    connecting_at_a_stop("run", &|mode: &str| run(&dir, &[], mode));
}

#[test]
fn a_stop_during_a_connect_that_hangs_in_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = stop_sources("net-stop-connecting-build");
    build(&dir, &[]);
    connecting_at_a_stop("build", &|mode: &str| built(&dir, mode));
}

/// The bytes of `caller`'s request before its body.
fn head_of(caller: &mut TcpStream) -> String {
    let mut head = Vec::new();
    let mut byte = [0];
    while !head.ends_with(b"\r\n\r\n") {
        caller.read_exact(&mut byte).expect("the request's head");
        head.push(byte[0]);
    }
    String::from_utf8(head).expect("the request's head as text")
}

/// What `net/early.sw` says of a server that does `serve` with its call: a
/// request of 16 MiB, whose head has been read.
fn posting(how: &str, start: Start, serve: impl FnOnce(TcpStream) + Send + 'static) -> String {
    let listener = std::net::TcpListener::bind(("127.0.0.1", 0)).expect("a listener");
    let port = listener.local_addr().expect("its address").port();
    let mut command = start("early");
    command.arg(port.to_string());
    let child = command
        .stdin(Stdio::null())
        .stdout(Stdio::piped())
        .stderr(Stdio::piped())
        .spawn()
        .expect("start the program");
    listener.set_nonblocking(true).expect("not to wait");
    let since = std::time::Instant::now();
    let mut caller = loop {
        match listener.accept() {
            Ok((caller, _)) => break caller,
            Err(_) if since.elapsed() < PATIENCE => std::thread::sleep(Duration::from_millis(20)),
            Err(error) => panic!("{how}: nobody called: {error}"),
        }
    };
    caller.set_nonblocking(false).expect("to wait");
    caller
        .set_read_timeout(Some(PATIENCE))
        .expect("a read limit");
    let head = head_of(&mut caller);
    assert!(
        head.contains("content-length: 16777216\r\n"),
        "{how}: {head}"
    );
    let server = std::thread::spawn(move || serve(caller));
    let ran = child.wait_with_output().expect("the program's end");
    server.join().expect("the server");
    assert!(ran.status.success(), "{how}: {}", text(&ran.stderr));
    text(&ran.stdout).to_string()
}

/// Servers that answer before they have the whole request (RFC 9112 §9.5),
/// and one that is only slow.
fn answered_early(how: &str, start: Start) {
    const REFUSED: &[u8] = b"HTTP/1.1 413 Too Large\r\ncontent-length: 2\r\n\r\nno";
    const TAKEN: &[u8] = b"HTTP/1.1 200 OK\r\ncontent-length: 2\r\n\r\nhi";
    let body = 16 << 20;

    // It reads no more and leaves the connection open, until the client,
    // which has its answer, closes it.
    let said = posting(how, start, |mut caller| {
        caller.write_all(REFUSED).expect("write");
        std::thread::sleep(Duration::from_secs(3));
        let _ = to_the_end(&mut caller);
    });
    assert_eq!(said, "413 no\nin time\n", "{how}: left open");

    // It closes at once: a reset, since the body is unread.
    let said = posting(how, start, |mut caller| {
        caller.write_all(REFUSED).expect("write");
        std::thread::sleep(Duration::from_millis(300));
    });
    assert_eq!(said, "413 no\nin time\n", "{how}: closed");

    // It is slow, and says nothing until it has the whole body. A pause for
    // each MiB, not each read: how much a read gives is the system's choice,
    // and the time it all takes must stay far under the call's limit.
    let said = posting(how, start, move |mut caller| {
        let mut buffer = vec![0; 1 << 20];
        for _ in 0..body >> 20 {
            std::thread::sleep(Duration::from_millis(100));
            caller.read_exact(&mut buffer).expect("the body");
        }
        caller.write_all(TAKEN).expect("write");
    });
    assert_eq!(said, "200 hi\nin time\n", "{how}: slow");

    // It says yes from the head and then reads: it gets the whole body.
    let said = posting(how, start, move |mut caller| {
        caller.write_all(TAKEN).expect("write");
        std::thread::sleep(Duration::from_millis(300));
        assert_eq!(to_the_end(&mut caller).len(), body, "the whole body");
    });
    assert_eq!(said, "200 hi\nin time\n", "{how}: read on");
}

fn early_sources(name: &str) -> std::path::PathBuf {
    let dir = work_dir(name);
    std::fs::write(dir.join("serve.sw"), include_str!("net/early.sw")).expect("write the source");
    dir
}

#[test]
fn an_answer_before_the_whole_request_on_the_machine() {
    let dir = early_sources("net-early");
    answered_early("run", &|mode: &str| run(&dir, &[], mode));
}

#[test]
fn an_answer_before_the_whole_request_in_a_built_executable() {
    if !have_cc() {
        return;
    }
    let dir = early_sources("net-early-build");
    build(&dir, &[]);
    answered_early("build", &|mode: &str| built(&dir, mode));
}

#[cfg(feature = "native")]
#[test]
fn sockets_in_optimized_native_code() {
    if !super::optimize::have_clang() {
        return;
    }
    let dir = sources("net-optimize");
    build(&dir, &["--optimize"]);
    let start = |mode: &str| built(&dir, mode);
    friendly("build --optimize", &start);
    checks("build --optimize", &start);
    hostile("build --optimize", &start);
}
