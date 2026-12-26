//! `tls-measure ADDRESS PORT NAME MILLIS [get]`: connects to ADDRESS, secures
//! the connection with NAME, and with `get` asks for `/` once. One line for
//! each step, with its time.
use std::net::{TcpStream, ToSocketAddrs};
use std::time::{Duration, Instant};

extern crate self as stitchwort_rt;

// What crates/tls names of the runtime, without the rest of it.
#[path = "../../../crates/rt/src/host/session.rs"]
pub mod session;
pub mod host {
    pub use crate::session;
    pub mod net {
        pub type Secure = fn(
            std::net::TcpStream,
            &str,
            std::time::Instant,
        )
            -> Result<Box<dyn super::session::Session>, super::session::Fault>;
        pub fn use_secure(_: Secure) {}
    }
}
#[path = "../../../crates/tls/src/lib.rs"]
mod tls;

use host::session::{Fault, Got};

fn run(args: &[String]) -> Result<(), Fault> {
    let millis = Duration::from_millis(args[3].parse().expect("millis"));
    let start = Instant::now();
    let until = start + millis;
    let address = (args[0].as_str(), args[1].parse::<u16>().expect("port"))
        .to_socket_addrs()
        .expect("look up")
        .next()
        .expect("an address");
    let socket = TcpStream::connect_timeout(&address, millis).expect("connect");
    socket.set_nodelay(true).expect("nodelay");
    socket.set_nonblocking(true).expect("nonblocking");
    println!("connected after {:?}", start.elapsed());
    let mut session = tls::secure(socket, &args[2], until)?;
    println!("secured after {:?}", start.elapsed());
    if args.get(4).is_some_and(|a| a == "get") {
        let request = format!(
            "GET / HTTP/1.1\r\nHost: {}\r\nUser-Agent: test-client\r\nConnection: close\r\n\r\n",
            args[2]
        );
        let sent = session.send(&[request.as_bytes()], until)?;
        println!("request sent: {sent}");
        let mut all = Vec::new();
        let mut buffer = vec![0; 65536];
        let end = loop {
            match session.receive(&mut buffer, until)? {
                Got::Bytes(n) => all.extend_from_slice(&buffer[..n]),
                Got::End => break "the end was said",
                Got::Nothing => break "time passed",
            }
        };
        let text = String::from_utf8_lossy(&all);
        println!(
            "{} bytes, {end}, first line: {}",
            all.len(),
            text.lines().next().unwrap_or("")
        );
        session.finish();
        println!("done after {:?}", start.elapsed());
    }
    Ok(())
}

fn main() {
    let args: Vec<String> = std::env::args().skip(1).collect();
    let start = Instant::now();
    if let Err(Fault { code, why }) = run(&args) {
        println!("{code} after {:?}: {why}", start.elapsed());
        std::process::exit(1);
    }
}
