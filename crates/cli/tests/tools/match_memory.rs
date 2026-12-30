//! The memory that compiling a `match` takes.

use std::process::Command;

use crate::library::{FRESH, Fresh as _};
use crate::temp_folder::TempFolder;

/// A pattern of 6,000 components is a pair in a pair, 6,000 deep, and each
/// level's rows were kept until the innermost was done: 2.9 GB (SW-9199). The
/// argument is no tuple, so that the check ends at the pattern.
#[test]
fn a_long_tuple_pattern_keeps_one_level_s_rows() {
    let dir = TempFolder::new("stitchwort-match-memory");
    let pattern = format!("({}_)", "_, ".repeat(5_999));
    let program =
        format!("import Std (Nat)\n\ndef f (x: Nat): Nat := match x with\n  | {pattern} => 0\n");
    std::fs::write(dir.join("long.sw"), program).unwrap();
    let out = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .args(["check", FRESH, "long.sw"])
        .current_dir(&*dir)
        .fresh_output();
    let said = String::from_utf8_lossy(&out.stderr);
    assert!(said.contains("[E-TYPE-MISMATCH]"), "{said}");
    #[cfg(unix)]
    {
        use nix::sys::resource::{UsageWho, getrusage};
        // Of the largest child: bytes on macOS, kilobytes elsewhere.
        let most = getrusage(UsageWho::RUSAGE_CHILDREN).unwrap().max_rss();
        let unit = if cfg!(target_os = "macos") { 1 } else { 1024 };
        let megabytes = most * unit / (1 << 20);
        println!("{megabytes} MB");
        assert!(megabytes < 1_000, "{megabytes} MB");
    }
}
