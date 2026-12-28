//! The indefinite article before a name that a message only knows when it is
//! printed.

/// `an` before a name that starts with A, E, I or O, and `a` otherwise. U is
/// left out, since names with it mostly start as in "unit": `Unit`, `UInt8`,
/// `User`.
pub fn article(name: &str) -> &'static str {
    match name.chars().next() {
        Some('A' | 'E' | 'I' | 'O' | 'a' | 'e' | 'i' | 'o') => "an",
        _ => "a",
    }
}

/// The type `name` in backticks after its article: ``an `Int` ``.
pub fn a_type(name: &str) -> String {
    format!("{} `{name}`", article(name))
}

#[cfg(test)]
mod tests {
    use super::a_type;

    #[test]
    fn the_article_goes_by_the_first_letter() {
        for (name, shown) in [
            ("Nat", "a `Nat`"),
            ("Int", "an `Int`"),
            ("Option Nat", "an `Option Nat`"),
            ("UInt8", "a `UInt8`"),
            ("(Nat, Int)", "a `(Nat, Int)`"),
        ] {
            assert_eq!(a_type(name), shown);
        }
    }
}
