//! `build --timings`: the time each phase of a build took, as a table on
//! standard error when the build ends (by any route, success or failure).
//!
//! Each [`Phases::mark`] closes the stretch since the previous mark (or the
//! start) and names it. Wall time comes from an `Instant`, CPU time (user
//! plus system, all threads) from `getrusage` on Unix; elsewhere the CPU
//! column is left out.

use std::time::{Duration, Instant};

/// The phases of one build so far; prints its table when dropped, if it
/// was asked to.
pub struct Phases {
    enabled: bool,
    last: Instant,
    last_cpu: Option<Duration>,
    rows: Vec<(&'static str, Duration, Option<Duration>)>,
}

impl Phases {
    /// Starts the clock. A disabled one records and prints nothing.
    pub fn new(enabled: bool) -> Phases {
        Phases {
            enabled,
            last: Instant::now(),
            last_cpu: if enabled { process_cpu() } else { None },
            rows: Vec::new(),
        }
    }

    /// Ends the current phase, called `name`.
    pub fn mark(&mut self, name: &'static str) {
        if !self.enabled {
            return;
        }
        let now = Instant::now();
        let cpu = process_cpu();
        let cpu_spent = cpu.zip(self.last_cpu).map(|(now, before)| now - before);
        self.rows.push((name, now - self.last, cpu_spent));
        self.last = now;
        self.last_cpu = cpu;
    }

    /// The table: one line a phase, then the total.
    fn table(&self) -> String {
        let width = self.rows.iter().map(|row| row.0.len()).max().unwrap_or(0);
        let with_cpu = self.rows.iter().all(|row| row.2.is_some());
        let line = |name: &str, wall: Duration, cpu: Option<Duration>| {
            let mut line = format!("  {name:<width$}  wall {:>9}", millis(wall));
            if let (true, Some(cpu)) = (with_cpu, cpu) {
                line.push_str(&format!("  cpu {:>9}", millis(cpu)));
            }
            line
        };
        let wall: Duration = self.rows.iter().map(|row| row.1).sum();
        let cpu: Option<Duration> = self.rows.iter().map(|row| row.2).sum();
        let mut lines = vec!["build timings:".to_string()];
        lines.extend(self.rows.iter().map(|&(n, w, c)| line(n, w, c)));
        lines.push(line("total", wall, cpu));
        lines.join("\n")
    }
}

impl Drop for Phases {
    fn drop(&mut self) {
        if self.enabled {
            eprintln!("{}", self.table());
        }
    }
}

fn millis(time: Duration) -> String {
    format!("{:.1} ms", time.as_secs_f64() * 1000.0)
}

/// The CPU time this process has used so far.
#[cfg(unix)]
fn process_cpu() -> Option<Duration> {
    use nix::sys::resource::{UsageWho, getrusage};
    use nix::sys::time::TimeValLike;
    let usage = getrusage(UsageWho::RUSAGE_SELF).ok()?;
    let time =
        |t: nix::sys::time::TimeVal| Duration::from_micros(t.num_microseconds().max(0) as u64);
    Some(time(usage.user_time()) + time(usage.system_time()))
}

#[cfg(not(unix))]
fn process_cpu() -> Option<Duration> {
    None
}
