//! `STITCHWORT_OPEN_COUNTS=1`: how often each reader opens a glued call, and
//! how much each read-back writes (docs/proposals/folded-lets.md, §4.1,
//! "Measured opens"). A `let`'s value is, today, a slot's value or a glued
//! call with no marker of its own, so the count is of calls opened
//! ([`Value::Call`](crate::value::Value::Call) forced to its unfolding): the
//! values a folded `let` would stay a name for. Nothing is changed by
//! counting. The timings report prints the tables. Counted over the whole
//! process, every thread together. Off, a count costs one relaxed load.
//!
//! A count belongs to a *scope*, a label an elaborator reader sets for its
//! duration ([`scope`]), and to an *entry*: the read-back function that did
//! the opening, with the line that called it (`quote_folded@lift.rs:910`), or
//! `force` for an opening made by a plain `force`.

use crate::collections::HashMap;
use std::cell::Cell;
use std::fmt::Write;
use std::panic::Location;
use std::sync::Mutex;
use std::sync::atomic::{AtomicU8, Ordering::Relaxed};

/// What a scope or an entry opened and wrote.
#[derive(Default, Clone, Copy)]
struct Row {
    /// Read-backs begun.
    readbacks: u64,
    /// Nodes they visited.
    nodes: u64,
    /// Read-backs that stopped at their cap, or at the size limit.
    capped: u64,
    /// Calls opened (forced to their unfolding).
    opens: u64,
    /// Of those, unfoldings computed now rather than served from the call's
    /// kept one.
    computed: u64,
}

impl Row {
    fn add(&mut self, other: Row) {
        self.readbacks += other.readbacks;
        self.nodes += other.nodes;
        self.capped += other.capped;
        self.opens += other.opens;
        self.computed += other.computed;
    }
}

type Entry = Option<(&'static str, &'static Location<'static>)>;

static ROWS: Mutex<Option<HashMap<(&'static str, String), Row>>> = Mutex::new(None);

/// 0 before the variable is read, then 1 for off and 2 for on.
static STATE: AtomicU8 = AtomicU8::new(0);

thread_local! {
    static SCOPE: Cell<&'static str> = const { Cell::new("(unscoped)") };
    static ENTRY: Cell<Entry> = const { Cell::new(None) };
}

/// Turns counting on for a test that can't set the environment before the
/// first read of [`on`].
#[doc(hidden)]
pub fn force_on_for_tests() {
    STATE.store(2, Relaxed);
}

/// Whether `STITCHWORT_OPEN_COUNTS=1`.
#[inline]
pub fn on() -> bool {
    match STATE.load(Relaxed) {
        0 => read_variable(),
        state => state == 2,
    }
}

#[cold]
fn read_variable() -> bool {
    let on = std::env::var("STITCHWORT_OPEN_COUNTS").is_ok_and(|v| v == "1");
    STATE.store(if on { 2 } else { 1 }, Relaxed);
    on
}

/// Restores the previous scope when dropped.
#[must_use]
pub struct Scope(Option<&'static str>);

impl Drop for Scope {
    fn drop(&mut self) {
        if let Some(previous) = self.0 {
            SCOPE.with(|s| s.set(previous));
        }
    }
}

/// Names the reader running until the guard drops: what its opens and
/// read-backs are counted under. Nested scopes count under the innermost.
#[inline]
pub fn scope(label: &'static str) -> Scope {
    if on() {
        Scope(Some(SCOPE.with(|s| s.replace(label))))
    } else {
        Scope(None)
    }
}

/// Restores the previous entry when dropped.
#[must_use]
pub struct EntryGuard(Option<Entry>);

impl Drop for EntryGuard {
    fn drop(&mut self) {
        if let Some(previous) = self.0 {
            ENTRY.with(|e| e.set(previous));
        }
    }
}

/// A read-back function `name`, called at `at`, begins.
#[inline]
pub fn entry(name: &'static str, at: &'static Location<'static>) -> EntryGuard {
    if on() {
        record(
            Row {
                readbacks: 1,
                ..Row::default()
            },
            Some((name, at)),
        );
        EntryGuard(Some(ENTRY.with(|e| e.replace(Some((name, at))))))
    } else {
        EntryGuard(None)
    }
}

/// The innermost read-back finished having visited `nodes` nodes.
#[inline]
pub fn readback_done(nodes: u64, capped: bool) {
    if on() {
        record(
            Row {
                nodes,
                capped: u64::from(capped),
                ..Row::default()
            },
            ENTRY.with(Cell::get),
        );
    }
}

/// A call was opened; `computed` if its unfolding had to be computed.
#[inline]
pub fn opened(computed: bool) {
    if on() {
        record(
            Row {
                opens: 1,
                computed: u64::from(computed),
                ..Row::default()
            },
            ENTRY.with(Cell::get),
        );
    }
}

#[inline(never)]
fn record(row: Row, entry: Entry) {
    let scope = SCOPE.with(Cell::get);
    let name = match entry {
        Some((name, at)) => format!("{name}@{}:{}", short(at.file()), at.line()),
        None => "force".to_owned(),
    };
    let mut guard = ROWS.lock().unwrap();
    guard
        .get_or_insert_with(HashMap::default)
        .entry((scope, name))
        .or_default()
        .add(row);
}

fn short(file: &str) -> &str {
    file.rsplit("crates/").next().unwrap_or(file)
}

/// The total of calls opened so far: for tests.
pub fn total_opens() -> u64 {
    let guard = ROWS.lock().unwrap();
    guard
        .as_ref()
        .map_or(0, |rows| rows.values().map(|r| r.opens).sum())
}

const TOP: usize = 30;

/// The report's lines, if the counters are on.
pub fn report() -> Option<String> {
    if !on() {
        return None;
    }
    let guard = ROWS.lock().unwrap();
    let empty = HashMap::default();
    let rows = guard.as_ref().unwrap_or(&empty);
    let mut out = String::new();
    let _ = writeln!(
        out,
        "open counts (calls forced to their unfolding, by reader; docs/proposals/\
         folded-lets.md §4.1)"
    );
    let header = |out: &mut String, what: &str| {
        let _ = writeln!(
            out,
            "{:>12} {:>10} {:>14} {:>10} {:>8}  {what}",
            "opens", "computed", "nodes written", "read-backs", "capped"
        );
    };
    let mut by_scope: HashMap<&str, Row> = HashMap::default();
    let mut total = Row::default();
    for ((scope, _), row) in rows {
        by_scope.entry(scope).or_default().add(*row);
        total.add(*row);
    }
    let line = |out: &mut String, row: &Row, what: &str| {
        let _ = writeln!(
            out,
            "{:>12} {:>10} {:>14} {:>10} {:>8}  {what}",
            row.opens, row.computed, row.nodes, row.readbacks, row.capped
        );
    };
    let _ = writeln!(out, "by scope (the reader that was running):");
    header(&mut out, "scope");
    let mut scopes: Vec<_> = by_scope.into_iter().collect();
    scopes.sort_by(|a, b| b.1.opens.cmp(&a.1.opens).then(a.0.cmp(b.0)));
    for (scope, row) in &scopes {
        line(&mut out, row, scope);
    }
    line(&mut out, &total, "(all)");
    let _ = writeln!(out, "by scope and entry, most opens and nodes first:");
    header(&mut out, "scope > entry");
    let mut entries: Vec<_> = rows.iter().collect();
    entries.sort_by(|a, b| {
        (b.1.opens, b.1.nodes)
            .cmp(&(a.1.opens, a.1.nodes))
            .then(a.0.cmp(b.0))
    });
    for ((scope, entry), row) in entries.into_iter().take(TOP) {
        line(&mut out, row, &format!("{scope} > {entry}"));
    }
    Some(out)
}

#[cfg(test)]
mod tests {
    use super::*;

    /// Counts go to the innermost scope and entry, and a scope's end gives
    /// the outer one back.
    #[test]
    fn counts_belong_to_the_innermost_scope() {
        force_on_for_tests();
        let outer = scope("test outer");
        {
            let _inner = scope("test inner");
            let _e = entry("test_fn", Location::caller());
            opened(true);
            opened(false);
            readback_done(7, false);
        }
        opened(false);
        drop(outer);
        let report = report().expect("on");
        let row = |what: &str| {
            report
                .lines()
                .find(|l| l.ends_with(what))
                .unwrap_or_else(|| panic!("no row {what}:\n{report}"))
                .split_whitespace()
                .map(|w| w.parse::<u64>().unwrap_or(0))
                .take(5)
                .collect::<Vec<_>>()
        };
        let inner = row("test inner");
        assert_eq!((inner[0], inner[1], inner[2], inner[3]), (2, 1, 7, 1));
        assert_eq!(row("test outer")[0], 1);
        assert!(total_opens() >= 3);
    }
}
