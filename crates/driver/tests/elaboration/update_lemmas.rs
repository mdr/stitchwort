//! Every record-update lemma `T.f.update.g` that should exist is declared
//! (SW-6273): the generator drops a lemma whose elaboration fails, so a
//! missing one is only noticed by looking for it.

use std::path::Path;

use stitchwort_driver::driver::Session;

#[test]
fn nested_record_fields_get_every_update_lemma() {
    let path = Path::new(env!("CARGO_MANIFEST_DIR"))
        .join("../../examples/accept/effect-pass-computations.sw");
    let text = std::fs::read_to_string(&path).unwrap();
    let mut session = Session::with_test_library();
    if let Err(errors) = session.load(&path.display().to_string(), &text) {
        panic!("{errors:#?}");
    }
    let g = &session.elab.ev();
    let declared: Vec<String> = g
        .env
        .defs()
        .iter()
        .map(|d| d.path().to_string())
        .filter(|p| p.starts_with("Main."))
        .collect();
    // Updating either field of a record is read back through either field.
    for lemma in [
        "Main.Box.content.update.content",
        "Main.Labelled.label.update.label",
        "Main.Labelled.label.update.inner",
        "Main.Labelled.inner.update.label",
        "Main.Labelled.inner.update.inner",
    ] {
        assert!(
            declared.iter().any(|p| p == lemma),
            "`{lemma}` was not declared"
        );
    }
}
