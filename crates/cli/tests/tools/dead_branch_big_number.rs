//! Checking a definition doesn't compute a huge number that only a branch
//! the check can't rule out would use (SW-7434): `tower 6 3` is 3^(16^6),
//! which took the kernel 57 s to multiply out while reading back the goal
//! of `loop`'s equations, though no run ever reaches the call. Nor does
//! generating a definition's equations compute one in a hypothesis's type
//! (SW-7436).

use std::process::{Command, Stdio};
use std::time::{Duration, Instant};

const SOURCE: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

def loop (k: Nat) (acc: Nat): Nat := match k with
  | 0 => acc
  | Succ j => if k == 1000 then loop j (acc + (tower 6 3) % 7) else loop j (acc + 1)
";

/// `tower 7 3` (3^(16^7)) in a hypothesis's type, under a test on a
/// parameter: reading the type back to write `f`'s equations multiplied it
/// out each time (over 45 s; `tower 6 3` took 17 s), and the kernel did it
/// again to compare the computed remainder with `f`'s own type.
const HYPOTHESIS: &str = "namespace Probe

def tower: Nat -> Nat -> Nat
  | 0, x => x
  | Succ k, x => tower k (x * x * x * x * x * x * x * x * x * x * x * x * x * x * x * x)

def f (k: Nat) (h: ∀ (u: Nat) => (if k == 1000 then tower 7 3 % 7 else u) = u): Nat := match k with
  | 0 => 0
  | Succ j => j
";

#[test]
fn a_huge_number_in_an_unreachable_branch_is_not_computed_by_check() {
    checks_within_30_s(SOURCE, "dead-branch");
}

#[test]
fn a_huge_number_in_a_hypothesis_is_not_computed_for_its_equations() {
    checks_within_30_s(HYPOTHESIS, "hypothesis");
}

fn checks_within_30_s(source: &str, name: &str) {
    let dir = std::env::temp_dir().join(format!("stitchwort-{name}-{}", std::process::id()));
    std::fs::create_dir_all(&dir).expect("create temp dir");
    let path = dir.join("probe.sw");
    std::fs::write(&path, source).expect("write source");
    let mut child = Command::new(env!("CARGO_BIN_EXE_stitchwort"))
        .arg("check")
        .arg("--cache-dir")
        .arg(dir.join("cache"))
        .arg(&path)
        .stdout(Stdio::null())
        .stderr(Stdio::null())
        .spawn()
        .expect("run stitchwort");
    let start = Instant::now();
    let status = loop {
        if let Some(status) = child.try_wait().expect("wait") {
            break Some(status);
        }
        if start.elapsed() > Duration::from_secs(30) {
            child.kill().expect("kill the check");
            child.wait().expect("reap");
            break None;
        }
        std::thread::sleep(Duration::from_millis(50));
    };
    let _ = std::fs::remove_dir_all(&dir);
    let status = status.expect("check took over 30 s: it computed the huge number");
    assert!(status.success(), "check failed: {status}");
}
