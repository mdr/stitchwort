//! What a walk over a value has met, so that a part the value shares is
//! walked once.
//!
//! A value is a graph: `let t := full n; Node t t` holds `t` once, and forty
//! such steps make a value of forty nodes that is a tree of 2^40. A walk that
//! goes into both fields takes the tree's time, and as forcing a constructor
//! costs no evaluation step, no limit ends it.

use stitchwort_core::Value;
use stitchwort_core::collections::HashMap;

/// The fields and arguments met, by address, each with what the walk keeps
/// about them.
pub(crate) struct Met<T>(HashMap<*const Value, (Value, T)>);

impl<T> Met<T> {
    pub(crate) fn new() -> Met<T> {
        Met(HashMap::default())
    }

    /// What was kept for `parts`, if these same ones (not equal ones) were
    /// met before.
    pub(crate) fn kept(&self, parts: &[Value]) -> Option<&T> {
        self.0.get(&parts.as_ptr()).map(|(_, kept)| kept)
    }

    /// Keeps `what` for `parts`, which `holder` holds. The holder is kept
    /// alive: forcing can make a value only the walk has, whose address
    /// would otherwise be free for another.
    pub(crate) fn keep(&mut self, parts: &[Value], holder: &Value, what: T) {
        self.0.insert(parts.as_ptr(), (holder.clone(), what));
    }
}

impl Met<()> {
    /// Whether `parts`, which `holder` holds, are met for the first time.
    pub(crate) fn first(&mut self, parts: &[Value], holder: &Value) -> bool {
        // Nothing to walk, and no parts have an address of their own.
        if parts.is_empty() || self.kept(parts).is_some() {
            return false;
        }
        self.keep(parts, holder, ());
        true
    }
}

/// `leaf` under `depth` constructors of two fields, both the same value: a
/// tree of 2^`depth` leaves.
#[cfg(test)]
pub(crate) fn doubled(depth: usize, leaf: Value) -> Value {
    (0..depth).fold(leaf, |x, _| {
        Value::Ctor(stitchwort_core::DataId(0), 1, vec![x.clone(), x].into())
    })
}
