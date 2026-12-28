//! Starting a command as `nohup` would, or as a shell would.

use std::os::unix::process::CommandExt;
use std::process::Command;

use nix::sys::signal::{SigHandler, Signal, signal};

/// Has `command` start with `ignored` ignored and the other signals that end
/// a process not, whatever this test process was started with.
pub fn ignoring(command: &mut Command, ignored: Option<Signal>) {
    let set = move || {
        for s in [
            Signal::SIGINT,
            Signal::SIGTERM,
            Signal::SIGHUP,
            Signal::SIGQUIT,
        ] {
            let to = if Some(s) == ignored {
                SigHandler::SigIgn
            } else {
                SigHandler::SigDfl
            };
            // SAFETY: neither disposition runs any code.
            #[allow(unsafe_code)]
            unsafe { signal(s, to) }?;
        }
        Ok(())
    };
    // SAFETY: between `fork` and `exec` this only calls `signal`, which is
    // async-signal-safe.
    #[allow(unsafe_code)]
    unsafe {
        command.pre_exec(set);
    }
}
