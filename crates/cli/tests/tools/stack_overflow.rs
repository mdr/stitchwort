//! A pass that overflows the stack ends the CLI with a message and its own
//! exit status, not silently (SW-5126).

use std::process::Command;

#[cfg(unix)]
#[test]
fn running_out_of_stack_says_so() {
    let output = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["dev", "overflow-stack"])
        .output()
        .expect("runs");
    let stderr = String::from_utf8_lossy(&output.stderr);
    assert!(
        stderr.contains("error: Stitchwort ran out of stack"),
        "{stderr:?}, {:?}",
        output.status
    );
    assert_eq!(output.status.code(), Some(4), "{stderr}");
}
