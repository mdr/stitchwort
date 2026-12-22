//! A hash of this crate's own source (`STITCHWORT_NATIVE_FINGERPRINT`), for
//! the caches of machine code: the build fingerprint covers the driver's
//! crates and `Cargo.lock`, and the driver doesn't depend on this one.

use std::path::PathBuf;

#[path = "../driver/src/fingerprint.rs"]
#[allow(dead_code)]
mod fingerprint;

fn main() {
    let manifest = PathBuf::from(std::env::var("CARGO_MANIFEST_DIR").expect("set by cargo"));
    let root = manifest.join("../..");
    println!("cargo:rerun-if-changed=../driver/src/fingerprint.rs");
    // The folder too, for a new file.
    println!("cargo:rerun-if-changed=src");
    let mut sources = Vec::new();
    for file in fingerprint::source_files(&root, "crates/native") {
        println!("cargo:rerun-if-changed={}", root.join(&file).display());
        let text = std::fs::read(root.join(&file)).expect("a source file can be read");
        sources.push((file.to_string_lossy().into_owned(), text));
    }
    let hash = fingerprint::fingerprint(None, &sources, "", "");
    println!("cargo:rustc-env=STITCHWORT_NATIVE_FINGERPRINT={hash}");
}
