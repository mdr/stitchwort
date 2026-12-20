//! The `STITCHWORT_*` environment variables, as `docs/testing.md` lists them
//! (SW-7355).
//!
//! The list is that page's table, embedded when the CLI is built and read
//! here, so the page, `stitchwort dev env` and the test that every name the
//! code reads has a row (`tests/tools/env_switches.rs`) share one source and
//! can't drift.

const TESTING: &str = include_str!("../../../docs/testing.md");

/// The names in the table, in the page's (alphabetical) order.
pub fn names() -> Vec<&'static str> {
    names_in(TESTING)
}

/// The names in the table rows of `page`: lines that start ``| `STITCHWORT_X` |``.
pub fn names_in(page: &str) -> Vec<&str> {
    page.lines()
        .filter_map(|line| {
            let rest = line.strip_prefix("| `")?;
            let name = &rest[..rest.find('`')?];
            name.starts_with("STITCHWORT_").then_some(name)
        })
        .collect()
}

/// What `stitchwort dev env` prints: a line `NAME=VALUE` for each switch in
/// the table that `lookup` finds, then one line with the names of the rest.
pub fn report(lookup: impl Fn(&str) -> Option<String>) -> String {
    let mut set = String::new();
    let mut unset = Vec::new();
    for name in names() {
        match lookup(name) {
            Some(value) => set.push_str(&format!("{name}={value}\n")),
            None => unset.push(name),
        }
    }
    if set.is_empty() {
        set.push_str("(none set)\n");
    }
    format!(
        "{set}not set: {}\nsee docs/testing.md, \"Every STITCHWORT_ environment variable\"\n",
        unset.join(" ")
    )
}

#[cfg(test)]
mod tests {
    use super::*;

    #[test]
    fn a_row_gives_its_name() {
        let page =
            "| Name |\n|---|\n| `STITCHWORT_A_B` | does a thing | switch |\nprose `STITCHWORT_C`\n";
        assert_eq!(names_in(page), [format!("{}A_B", "STITCHWORT_")]);
    }

    #[test]
    fn the_embedded_table_has_rows() {
        assert!(names().contains(&"STITCHWORT_TIMINGS"));
    }
}
