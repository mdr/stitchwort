//! The namespace edges, and the longest-namespace lookup under them, against
//! the straightforward versions they replaced (SW-4829): the edges feed
//! check-cache keys, so any difference matters.

use std::collections::BTreeMap;

use stitchwort_syntax::{FileId, parse_module_recovering};

use stitchwort_syntax::Span;

use super::{Edge, FileSketch, KeyKind};
use crate::Elaborator;

/// The first version of `longest_namespace`: every namespace is tried.
fn longest_namespace_reference(e: &Elaborator, path: &str, equal: bool) -> Option<String> {
    e.session
        .project
        .iter()
        .filter(|q| (equal && q.as_str() == path) || path.starts_with(&format!("{q}.")))
        .max_by_key(|q| q.len())
        .cloned()
}

/// A project: each namespace's files, as texts.
fn project() -> Vec<(&'static str, Vec<&'static str>)> {
    vec![
        ("Aoc", vec!["namespace Aoc\n\ndef y(): Nat := 1\n"]),
        (
            "Aoc.Grid",
            vec!["namespace Aoc.Grid\n\ndef z(): Nat := 1\n"],
        ),
        (
            "Aoc.Grid.Cell",
            vec!["namespace Aoc.Grid.Cell\n\ndef c(): Nat := 1\n"],
        ),
        (
            "Lib",
            vec![
                "namespace Lib\n\ntype Range: Type =\n  | MkRange (n: Nat)\n\ndef Range.parse(n: Nat): Range := MkRange n\n",
            ],
        ),
        ("Lib.Sub", vec!["namespace Lib.Sub\n\ndef s(): Nat := 1\n"]),
        (
            "Lib.Sub.Deep",
            vec!["namespace Lib.Sub.Deep\n\ndef d(): Nat := 1\n"],
        ),
        (
            "Wild",
            vec![
                "namespace Wild\n\ndef w1(): Nat := 1\n",
                "namespace Wild\n\ndef w2(): Nat := Lib.Sub.s()\n",
            ],
        ),
        // Qualified references, nested, and through the longest namespace.
        (
            "Qualified",
            vec![
                "namespace Qualified\n\ndef a(): Nat := Aoc.Grid.Cell.c() + Aoc.y() + Aoc.Grid.Missing.x\n",
                "namespace Qualified\n\ndef b(): Nat := Lib.Sub.Deep.d() + Lib.Range.parse 1 |> .n\n",
            ],
        ),
        // `import N (..)`, and the names it brings.
        (
            "Wildcard",
            vec![
                "namespace Wildcard\n\nimport Wild (..)\n\ndef u(): Nat := w1() + w2()\n",
                "namespace Wildcard\n\nimport Lib.Sub (..)\n\ndef v(): Nat := s()\n",
            ],
        ),
        // A namespace imported as a qualifier, renamed or not.
        (
            "Qualifiers",
            vec![
                "namespace Qualifiers\n\nimport Lib (Sub)\nimport Aoc (Grid as G)\n\ndef p(): Nat := Sub.s() + G.z() + Sub.Deep.d() + G.Cell.c()\n",
                "namespace Qualifiers\n\nimport Lib.Sub (Deep as D, s as t)\n\ndef q(): Nat := D.d() + t()\n",
            ],
        ),
        // A declared name that hides a namespace's name, and a type used
        // qualified: no edge.
        (
            "Hidden",
            vec![
                "namespace Hidden\n\ndef Lib.x(): Nat := 1\n\ndef h(): Nat := Lib.x()\n",
                "namespace Hidden\n\nimport Lib (Range)\n\ndef r(): Range := Range.parse 1\n",
            ],
        ),
        // Nothing but itself.
        (
            "Own",
            vec!["namespace Own\n\ndef Own.k(): Nat := 1\n\ndef o(): Nat := Own.k()\n"],
        ),
    ]
}

fn sketches(files: &[&str]) -> Vec<FileSketch> {
    files
        .iter()
        .map(|text| {
            let (module, errors) = parse_module_recovering(FileId::SCRATCH, text, 8 << 20);
            assert!(errors.is_empty(), "{text}\n{errors:#?}");
            FileSketch::of(&module)
        })
        .collect()
}

fn edges(e: &Elaborator, name: &str, files: &[FileSketch], new: bool) -> Vec<Edge> {
    let files: Vec<&FileSketch> = files.iter().collect();
    if new {
        e.namespace_edges_of(name, &files)
    } else {
        e.namespace_edges_with(name, &files, longest_namespace_reference)
    }
}

#[test]
fn edges_equal_the_reference_on_a_project() {
    let project = project();
    let mut e = Elaborator::new();
    e.set_project_namespaces(project.iter().map(|(n, _)| n.to_string()));
    let sketched: BTreeMap<&str, Vec<FileSketch>> = project
        .iter()
        .map(|(name, files)| (*name, sketches(files)))
        .collect();
    e.set_project_names(
        sketched
            .iter()
            .map(|(name, files)| {
                let names = files.iter().flat_map(FileSketch::direct_names);
                (name.to_string(), names.map(str::to_string).collect())
            })
            .collect(),
    );
    let mut total = 0;
    for (name, files) in &sketched {
        let new = edges(&e, name, files, true);
        let old = edges(&e, name, files, false);
        let show = |v: &[Edge]| -> Vec<(String, Span)> {
            v.iter().map(|x| (x.target.clone(), x.span)).collect()
        };
        assert_eq!(show(&new), show(&old), "edges of {name}");
        total += new.len();
    }
    // The project is built to have edges of every kind.
    assert!(total >= 12, "only {total} edges");
}

#[test]
fn longest_namespace_equals_the_reference() {
    let mut e = Elaborator::new();
    e.set_project_namespaces(["A", "A.B", "A.B.C", "AB", "D.E", "F"].map(str::to_string));
    let paths = [
        "A", "A.B", "A.B.C", "A.B.C.D", "A.B.X", "A.X", "A.", "AB", "AB.C", "B", "D", "D.E",
        "D.E.F.G", "F.F", "F.", "", ".", ".A", "A..B", "X.A.B",
    ];
    for path in paths {
        for equal in [false, true] {
            assert_eq!(
                e.longest_namespace(path, equal),
                longest_namespace_reference(&e, path, equal),
                "{path:?} {equal}"
            );
        }
    }
}

#[test]
fn typed_definitions_keep_their_written_heads_through_encoding() {
    let text = "namespace Areas\n\nimport Shapes (Shape, Area)\n\n\
                def shapeArea: Area Shape := { area = shape => 4 }\n\n\
                def listArea [a: Type] [auto d: Area a]: Area (List a) := { area = xs => 0 }\n\n\
                def count (x: Shape): Nat := 1\n\n\
                theorem t: 1 = 1 := refl\n";
    let sketch = &sketches(&[text])[0];
    let heads: Vec<(&str, &str)> = (sketch.typed.iter())
        .map(|(k, h)| (k.as_str(), h.as_str()))
        .collect();
    assert_eq!(heads, [("shapeArea", "Area"), ("listArea", "Area")]);
    let mut bytes = Vec::new();
    sketch.encode(&mut bytes);
    let mut rest = bytes.as_slice();
    let back = FileSketch::decode(&mut rest, FileId::SCRATCH).unwrap();
    assert!(rest.is_empty());
    assert_eq!(back.typed, sketch.typed);
}

#[test]
fn sketch_keys_keep_their_kinds_through_encoding() {
    let text = "namespace Areas\n\nimport Shapes (Shape)\n\n\
                type Pt = { x: Nat }\n\n\
                type Kind = | Big | Small\n\n\
                type Pair = (Nat, Nat)\n\n\
                def Shape.area (s: Shape): Nat := 1\n\n\
                theorem t: 1 = 1 := refl\n";
    let sketch = &sketches(&[text])[0];
    let mut kinds: Vec<(&str, KeyKind)> = (sketch.declared.iter())
        .map(|(k, kind)| (k.as_str(), *kind))
        .collect();
    kinds.sort_by_key(|(k, _)| *k);
    assert_eq!(
        kinds,
        [
            ("Kind", KeyKind::Type),
            ("Kind.Big", KeyKind::Constructor),
            ("Kind.Small", KeyKind::Constructor),
            ("Pair", KeyKind::Synonym),
            ("Pt", KeyKind::Type),
            ("Pt.x", KeyKind::Field),
            ("Shape.area", KeyKind::Definition),
            ("t", KeyKind::Theorem),
        ]
    );
    let mut bytes = Vec::new();
    sketch.encode(&mut bytes);
    let mut rest = bytes.as_slice();
    let back = FileSketch::decode(&mut rest, FileId::SCRATCH).unwrap();
    assert!(rest.is_empty());
    assert_eq!(back.declared, sketch.declared);
    // A sketch written before kinds were kept ends before them: it doesn't
    // decode, so its file is parsed again.
    let old = &bytes[..bytes.len() - 4 - sketch.declared.len()];
    assert!(FileSketch::decode(&mut &*old, FileId::SCRATCH).is_none());
}

#[test]
fn extensions_name_the_type_their_file_imports() {
    let mut e = Elaborator::new();
    e.set_project_namespaces(["Scanner", "Shelf", "Till"].map(String::from));
    e.set_project_names(BTreeMap::from([
        ("Scanner".to_string(), ["Barcode".to_string()].into()),
        ("Shelf".to_string(), ["Barcode".to_string()].into()),
    ]));
    let files = sketches(&[
        "namespace Till\n\nimport Scanner (Barcode)\n\n\
         def Barcode.extra (b: Barcode): Nat := 1\n\n\
         def List.extra (xs: List Nat): Nat := 1\n",
        "namespace Till\n\nimport Shelf (..)\n\n\
         def Barcode.spare (b: Barcode): Nat := 1\n\n\
         type Stamp = | Stamp\n\n\
         def Stamp.extra (s: Stamp): Nat := 1\n",
    ]);
    let files: Vec<&FileSketch> = files.iter().collect();
    let mut found = e.namespace_extensions_of("Till", &files);
    found.sort();
    let some = |s: &str| Some(s.to_string());
    assert_eq!(
        found,
        [
            ("Till.Barcode.extra".to_string(), some("Scanner.Barcode")),
            ("Till.Barcode.spare".to_string(), some("Shelf.Barcode")),
            ("Till.List.extra".to_string(), None),
        ]
    );
}
