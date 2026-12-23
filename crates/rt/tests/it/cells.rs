//! The cells the runtime makes itself have the shapes `stitchwort_rt::cells`
//! states (SW-7483): compiled code reads their fields with no size check.

use std::path::{Path, PathBuf};

use stitchwort_driver::driver::{Session, with_stack};
use stitchwort_rt::cells::{self, Ctor};
use stitchwort_rt::erasure::stored_count;
use stitchwort_rt::lower_main;

const STACK: usize = 256 * 1024 * 1024;

/// A program that loads `Files` and `Fail`, so every shape is found.
const PROGRAM: &str = "namespace CellsTest\n\nimport Std (Fail, FileError, Files, Path)\n\n\
    def read (path: Path): {Files} (Result Text FileError) := Files.read path\n\n\
    def main (): {IO} () :=\n  IO.print \"\"\n";

#[test]
fn every_shape_matches_its_declaration() {
    with_stack(STACK, || {
        let mut session = Session::for_stack(STACK);
        session.use_test_std_cache();
        session
            .load("test.sw", PROGRAM)
            .unwrap_or_else(|e| panic!("doesn't check: {e:?}"));
        let main = session.main().expect("main");
        let g = &session.elab.ev();
        let program =
            lower_main(g, session.elab.options.limits, main.term(), main.row).expect("lowers");
        let found = |want: Ctor, tag: u32| {
            let datas: Vec<_> = (0..g.env.datas().len())
                .map(stitchwort_core::DataId)
                .filter(|d| &**g.data(*d).name() == want.type_name)
                .collect();
            let [d] = datas[..] else {
                panic!("{} types called `{}`", datas.len(), want.type_name)
            };
            assert_eq!(tag as usize, want.index, "{want:?}: the runtime's tag");
            let ctor = g.data(d).ctors().get(want.index);
            let name = ctor.map(|c| c.name.to_string()).unwrap_or_default();
            assert_eq!(
                name.rsplit('.').next(),
                Some(want.name),
                "{want:?}: the declaration's constructor {}",
                want.index
            );
            assert_eq!(
                stored_count(g, d, want.index),
                want.fields,
                "{want:?}: the declaration's run-time fields"
            );
        };
        for (want, tag) in cells::STD {
            found(*want, tag(&program.shapes));
        }
        for want in [cells::LT, cells::EQ, cells::GT] {
            found(want, want.index as u32);
        }
    });
}

/// How many times each file makes a constructor cell by a call that doesn't
/// go through `cells`, outside its tests.
///
/// A new one: use a builder in `cells`, or check where its field count comes
/// from and add it here.
const DIRECT: &[(&str, usize)] = &[
    // The builders.
    ("rt/src/cells.rs", 14),
    // Two cells made again from another's fields (a pending list's, a
    // forwarded operation's) and a renamed operation's `L`s and `R`s.
    ("rt/src/effect.rs", 3),
    // Constants of the program's own constructors.
    ("rt/src/linked.rs", 1),
    // `HoleNew`'s cell, private to a `trmc` loop.
    ("rt/src/prims.rs", 1),
    // `Direct.Step.Entry`.
    ("rt/src/direct/handlers.rs", 1),
    // `sw_cell_new` itself, `sw_fit_cell`'s copy, and the layout probe's
    // three, which no program reads.
    ("rt/src/native_abi.rs", 5),
    // A program's `Con`, and the cell cache's miss.
    ("native/src/n1.rs", 2),
    // `translate`'s `Call`.
    ("native/src/n1/runtime.rs", 1),
];

#[test]
fn no_cell_is_made_elsewhere() {
    let crates = Path::new(env!("CARGO_MANIFEST_DIR")).join("..");
    let mut files = Vec::new();
    for dir in ["rt/src", "native/src"] {
        sources(&crates.join(dir), &mut files);
    }
    files.sort();
    let mut found = Vec::new();
    for file in files {
        let text = std::fs::read_to_string(&file).expect("a source");
        // Unit tests end a file.
        let code = text.split("\n#[cfg(test)]\nmod ").next().unwrap_or("");
        let count: usize = code
            .lines()
            .filter(|line| !line.trim_start().starts_with("//"))
            .filter(|line| !line.contains("fn cell_new("))
            .map(|line| {
                [
                    "Value::data(",
                    "Value::data::<",
                    "Value::data_vec(",
                    " cell_new(",
                    "helpers.cell_new",
                ]
                .iter()
                .map(|call| line.matches(call).count())
                .sum::<usize>()
            })
            .sum();
        if count > 0 {
            let name = file.strip_prefix(&crates).expect("under crates");
            found.push((name.display().to_string(), count));
        }
    }
    let mut want: Vec<(String, usize)> = DIRECT.iter().map(|(f, n)| (f.to_string(), *n)).collect();
    want.sort();
    found.sort();
    assert_eq!(found, want, "cells made directly (see `DIRECT`)");
}

fn sources(dir: &Path, files: &mut Vec<PathBuf>) {
    for entry in std::fs::read_dir(dir).expect("a source folder") {
        let path = entry.expect("an entry").path();
        if path.is_dir() {
            sources(&path, files);
        } else if path.extension().is_some_and(|x| x == "rs") {
            files.push(path);
        }
    }
}
