//! What the parameter that passes an interface's instance is called.

/// `Pretty` → `pretty`, `DecEq` → `decEq`, `Shapes.Area` → `area`.
pub fn dictionary_name(interface: &str) -> String {
    let last = interface.rsplit('.').next().unwrap_or(interface);
    let mut chars = last.chars();
    match chars.next() {
        Some(c) => c.to_lowercase().chain(chars).collect(),
        None => String::new(),
    }
}
