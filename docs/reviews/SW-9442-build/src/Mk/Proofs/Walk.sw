--| What the walk leaves when it finds no cycle.
namespace Mk.Proofs
import Mk (..)
import Mk.Spec (..)
import Std (List, Set, Text)

--| A record of what is finished that can be trusted.
type Sound (graph: Graph) (done: Done): Prop = {
  noted: ∀ (name: Text) => name ∈ done.seen ↔ name ∈ done.names,
  targets: ∀ (name ∈ done.names) => name ∈ graph,
  layered: Layered graph done.names
}

--| What walking `todo` from `done` to `out` did.
type Walks (graph: Graph) (open: Set Text) (todo: List Text) (done out: Done): Prop = {
  sound: Sound graph out,
  keeps: done.names ⊆ out.names,
  covers: ∀ (name ∈ todo) => name ∈ graph → name ∈ out.names,
  adds: ∀ (name ∈ out.names) => name ∈ done.names
    ∨ name ∈ open ∧ (∃ (root ∈ todo) => name = root ∨ Needs graph root name)
}

theorem sameDone ∀ [one other: Done] (same: Finished one = Finished other): one = other := cases

--| More to walk: what was done for `rest` is done for a longer list.
theorem widened ∀ (graph: Graph) (open: Set Text) (first name: Text) (rest: List Text)
    (root: name ∈ open ∧ (∃ (root ∈ rest) => name = root ∨ Needs graph root name)):
    name ∈ open ∧ (∃ (root ∈ [first, ..rest]) => name = root ∨ Needs graph root name) :=
  let (free, from, there, how) := root
  (free, from, Inr there, how)

theorem Sound.add ∀ (graph: Graph) (done: Done)
    (sound: Sound graph done) (name: Text)
    (target: name ∈ graph)
    (fresh: name ∉ done.names)
    (below: ∀ (need ∈ graph.needs name) => need ∈ graph → need ∈ done.names):
    Sound graph (done.add name) :=
  {
    noted = other =>
      {
        forward = member =>
          match (Set.containsInsertIff done.seen name other).forward member with
            | Inl same => Inl same.flipped
            | Inr old => Inr ((sound.noted other).forward old),
        backward = member =>
          (Set.containsInsertIff done.seen name other).backward
            (match member with
              | Inl same => Inl same.flipped
              | Inr old => Inr ((sound.noted other).backward old))
      },
    targets = other member =>
      match member with
        | Inl same => rewrite <- same then target
        | Inr old => sound.targets other old,
    layered = (fresh, below, sound.layered)
  }

theorem walkWalks ∀ (graph: Graph) (open: Set Text) (path todo: List Text) (done: Done)
    (within: open ⊆ graph)
    (sound: Sound graph done):
    ∀ (out: Done) => walk graph open path todo done = Finished out → Walks graph open todo done out :=
  match induct (walk graph open path todo done) with
    | eq1 open path done => out ran =>
      rewrite <- sameDone ran then
        { sound, keeps = _ member => member, covers = _ none => none.impossible, adds = _ member => Inl member }
    | eq2IfTrue open path done name rest h1 ih => out ran =>
      let later := ih within sound out ran
      {
        sound = later.sound,
        keeps = later.keeps,
        covers = other member target =>
          match member with
            | Inl same => later.keeps other (rewrite <- same then (sound.noted name).forward h1)
            | Inr more => later.covers other more target,
        adds = other member =>
          match later.adds other member with
            | Inl old => Inl old
            | Inr new => Inr (widened graph open name other rest new)
      }
    | eq2IfFalseIfTrueLooped open path done name rest h1 present cycle isLooped ih => out ran => (match ran with | ())
    | eq2IfFalseIfTrueFinished open path done name rest h1 present inner isFinished ih1 ih2 => out ran =>
      let down := ih1 (other free => within other (Set.containsOfRemove open name other free)) sound inner isFinished
      let fresh: name ∉ inner.names := member =>
        match down.adds name member with
          | Inl old => h1.read ((sound.noted name).backward old).read
          | Inr (free, _) => (Set.containsRemove open name).read free.read
      let added := Sound.add graph inner down.sound name (within name present) fresh down.covers
      let later := ih2 within added out ran
      {
        sound = later.sound,
        keeps = other old => later.keeps other (Inr (down.keeps other old)),
        covers = other member target =>
          match member with
            | Inl same => later.keeps other (Inl same)
            | Inr more => later.covers other more target,
        adds = other member =>
          match later.adds other member with
            | Inl (Inl same) => Inr (rewrite <- same then present, name, Inl byComputing, Inl same.flipped)
            | Inl (Inr old) =>
              match down.adds other old with
                | Inl older => Inl older
                | Inr (free, root, there, how) =>
                  let way: Needs graph name other := match how with
                    | Inl same => Directly name other (rewrite same then there)
                    | Inr more => Through name root other there more
                  Inr (Set.containsOfRemove open name other free, name, Inl byComputing, Inr way)
            | Inr new => Inr (widened graph open name other rest new)
      }
    | eq2IfFalseIfFalseIfTrue open path done name rest h1 notPresent h2 => out ran => (match ran with | ())
    | eq2IfFalseIfFalseIfFalse open path done name rest h1 notPresent h2 ih => out ran =>
      let later := ih within sound out ran
      {
        sound = later.sound,
        keeps = later.keeps,
        covers = other member target =>
          match member with
            | Inl same => (h2.read (rewrite same then target.read)).impossible
            | Inr more => later.covers other more target,
        adds = other member =>
          match later.adds other member with
            | Inl old => Inl old
            | Inr new => Inr (widened graph open name other rest new)
      }
