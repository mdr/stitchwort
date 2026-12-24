# `@[json]` in the module's order: what the review of stage 1 says to stages 2 and 3

SW-7759, 24 December 2026. Stage 1 moved the making of a mark's instance
from the parser to the elaborator, at the instance's own turn in the
module's order (`crates/elab/src/derive_mark.rs`; "As built" in §10 of
[deriving-from-shape.md](../proposals/deriving-from-shape.md)). The review
compared main's compiler with the lane's on 58 programs: where both accept
one, the JSON agrees. This is its answer on the seam, for whoever takes
the next stages.

## What stays

The elaborator's half is right: a placeholder that the module orders as an
instance, and a pass at its turn that reads the checked type, asks for the
fields' instances and has the generated source checked as any definitions.

## What has to move

1. **The parser should only record types with attributes.** Today
   `marks::expand` recognises `json` by the table `MARKS`, checks how the
   mark is used, and writes the placeholder. A mark that a library
   declares isn't known when a file is parsed.
2. **Recognising a mark, and making its placeholder, belong in the
   elaborator, once the imports resolve.** An attribute's name then
   resolves as any name does, to a row of a table that a library's
   declaration can fill (D4175). `note_marked` in `module.rs` is where the
   placeholders are found today; the items are collected before that, from
   declarations borrowed from the parsed files, so a placeholder made
   there needs an owner. The refusals of `Gen::new` (`E-MARK`) move with
   it, and `Module::refused_marks` goes.
3. **One placeholder must cover a whole group of types that hold each
   other.** (Done in stage 2, as one component of the module's order with
   a placeholder for each type, so that each keeps its instance's name
   and its errors.) With one for each type, two marked types that hold each other
   each wait for the other's, whatever the order. The group is the types'
   own (`data.group()` in the kernel); its functions to data are one
   group of definitions, those back another, and a type's shape refers to
   one it is inside by name (`SRef`).
4. **How a field holds the type is read from the checked type.** (Done in
   stage 2.) Whether it does is already (`FieldKind`). `Gen::holds` still finds `List`,
   `Option` and the type by how they are written, so a file's own `List`
   is taken for the library's (finding 9 of
   [SW-7692-json-mark.md](SW-7692-json-mark.md)).

## A trap met twice

What a generated definition uses decides when it can be checked, and the
parser's version got that from the module's scheduler for nothing. Written
by hand, the order went wrong in stage 1 (a default on a field that holds
the type needs the functions to data before the shape). `marks::Part`
states the order; a new part goes where its uses put it.
