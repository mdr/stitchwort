//! `STITCHWORT_TRACE_HOST`: a line on standard error for each operation a
//! program has the host perform, once it is done.
//!
//! A line gives names and sizes, never contents: a `Secret` is ordinary text
//! by the time it reaches the host (`Secret.reveal`, or `env.get`'s answer
//! before it is wrapped), so nothing here could tell a password from any
//! other text.

use std::io::Write;
use std::sync::OnceLock;

use super::table::Wire;

/// Whether the trace is on. The variable is read once.
pub fn on() -> bool {
    static ON: OnceLock<bool> = OnceLock::new();
    *ON.get_or_init(|| stitchwort_core::env_flag::env_flag("STITCHWORT_TRACE_HOST"))
}

/// Writes the line for the operation `name`, which was asked with `argument`
/// (empty for none) and gave `answer`, both already described by size. A
/// standard error that can't be written to is ignored, as `printError`
/// ignores it.
pub fn call(name: &str, argument: &str, answer: &str) {
    let line = format!("[host] {name}({argument}) => {answer}\n");
    let _ = std::io::stderr().lock().write_all(line.as_bytes());
}

/// `count` of `what`, as a line says a size: `1 byte`, `3 characters`.
pub fn count(count: usize, what: &str) -> String {
    let s = if count == 1 { "" } else { "s" };
    format!("{count} {what}{s}")
}

/// A text, by its size.
pub fn text(text: &str) -> String {
    count(text.chars().count(), "character")
}

/// Plain data by its shape and sizes: the parts of `Items` where there are
/// few and they aren't nested, else how many.
pub fn wire(wire: &Wire) -> String {
    match wire {
        Wire::Items(items)
            if items.len() <= 8 && !items.iter().any(|i| matches!(i, Wire::Items(_))) =>
        {
            let parts: Vec<String> = items.iter().map(part).collect();
            format!("[{}]", parts.join(", "))
        }
        other => part(other),
    }
}

fn part(wire: &Wire) -> String {
    match wire {
        Wire::Absent => "absent".into(),
        Wire::Number(_) => "a number".into(),
        Wire::Words(words) => text(words),
        Wire::Bytes(bytes) => count(bytes.len(), "byte"),
        Wire::Items(items) => count(items.len(), "item"),
    }
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_wire_is_described_by_its_sizes_only() {
        let words = |s: &str| Wire::Words(s.into());
        let flat = Wire::Items(vec![
            words("hünter2"),
            Wire::Number(8080.into()),
            Wire::Bytes(vec![7]),
            Wire::Absent,
        ]);
        assert_eq!(wire(&flat), "[7 characters, a number, 1 byte, absent]");
        assert_eq!(wire(&Wire::Items(vec![flat, words("x")])), "2 items");
        assert_eq!(wire(&Wire::Items(vec![Wire::Absent; 9])), "9 items");
    }
}
