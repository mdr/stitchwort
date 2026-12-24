-- Shapes of derived `==`, `<` and `T.ext` with proof fields that the review of
-- SW-7726 found untested (docs/reviews/SW-7726-derived-equality.md): a mutual
-- group, a `Prop` parameter, constructors with different proofs, and a
-- module's own `T.ext`.

import Std (List, Nat, Option)

-- Two records that hold each other.
type Folder = { size: Nat, ok: 1 ≤ size, files: List File }

type File = {
  bytes: Nat,
  small: bytes ≤ 9 ∨ 100 ≤ bytes,
  parent: Option Folder
}

def leaf: Folder := { size = 1, ok = byComputing, files = [] }

def file (parent: Option Folder): File := { bytes = 3, small = Inl byComputing, parent }

def folder: Folder := { size = 2, ok = byComputing, files = [file (Some leaf)] }

test "a mutual group" :=
  folder == { size = 2, ok = byComputing, files = [file (Some leaf)] }
    && folder ≠ { size = 2, ok = byComputing, files = [file None] }

test "a mutual group's order" := leaf < folder && !(folder < leaf) && file None < file (Some leaf)

theorem folderExt ∀ (a b: Folder) (size: a.size = b.size) (files: a.files = b.files): a = b := Folder.ext a b size files

theorem fileExt ∀ (a b: File) (bytes: a.bytes = b.bytes) (parent: a.parent = b.parent): a = b :=
  File.ext a b bytes parent

-- A proof whose proposition is a parameter.
type Holding (p: Prop) = { n: Nat, held: p }

def holding: Holding (1 ≤ 2) := { n = 1, held = byComputing }

test "a Prop parameter" := holding == holding && holding ≠ { n = 2, held = byComputing }

test "a Prop parameter's order" := holding < { n = 2, held = byComputing }

theorem holdingExt ∀ (a b: Holding (1 ≤ 2)) (n: a.n = b.n): a = b := Holding.ext a b n

-- Each constructor with a proof of its own.
type Shape =
  | Circle (r: Nat) (round: 1 ≤ r)
  | Rect (w: Nat) (h: Nat) (solid: 1 ≤ w ∧ 1 ≤ h)
  | Line (length: Nat) (long: 1 ≤ length ∨ length = 0)

def circle: Shape := Circle 1 byComputing

def rect: Shape := Rect 1 1 (byComputing, byComputing)

def line: Shape := Line 1 (Inl byComputing)

test "a proof for each constructor" := circle == circle && rect == rect && line == line && circle ≠ rect && rect ≠ line

test "their order" := circle < rect && rect < line && !(line < circle)

-- A module's own `T.ext` is used in place of the generated one. This one says
-- something else, so that a use of it shows which was found.
type Grade = { mark: Nat, passing: 1 ≤ mark ∧ mark ≤ 100 }

theorem Grade.ext ∀ (a b: Grade) (same: a.mark = b.mark): b.mark = a.mark := same.flipped

theorem ownExt ∀ (a b: Grade) (same: a.mark = b.mark): b.mark = a.mark := Grade.ext a b same
