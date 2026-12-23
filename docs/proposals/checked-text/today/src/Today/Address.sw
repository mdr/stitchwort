--| An address today, for checked-text.md: `"/parcels/{id:Nat}"` is a `Text`
--| the compiler reads, and the types of what uses it are computed from it
--| (routing.md's candidate C, cut down to reading and printing).
namespace Today.Address

import Std (List, Nat, Option, Text)

type Kind = | KNat | KText

def Kind.Value: Kind → Type
  | KNat => Nat
  | KText => Text

def Kind.show: (kind: Kind) → kind.Value → Text
  | KNat, n => Nat.toText n
  | KText, text => text

def Kind.read: (kind: Kind) → Text → Option kind.Value
  | KNat, text => text.toNat
  | KText, text => Some text

type Piece =
  | Lit (text: Text)
  | Var (name: Text) (kind: Kind)
  | Wrong (why: Text)

def Piece.of (segment: Text): Piece := match segment.stripPrefix "{" with
  | None => if segment.contains "{" ∨ segment.contains "}" then Wrong "a hole is a whole segment" else Lit segment
  | Some opened =>
    match opened.stripSuffix "}" with
      | None => Wrong "a hole ends with }"
      | Some inside =>
        match (inside.split ':').toList with
          | [name] => Var name KText
          | [name, "Text"] => Var name KText
          | [name, "Nat"] => Var name KNat
          | _ => Wrong "a hole's kind is Nat or Text"

def pieces (address: Text): List Piece :=
  (address.split '/').toList.filter (segment => ¬segment.isEmpty) |> .map Piece.of

--| The first thing wrong with an address, or `None`.
def problem (address: Text): Option Text :=
  if ¬address.startsWith "/" then Some "an address starts with /"
  else (pieces address).findMap (match some | Wrong why => why)

--| A function of an address's holes' values, in order.
def Takes: List Piece → Type → Type
  | [], h => h
  | [Var _ kind, ..rest], h => kind.Value → Takes rest h
  | [_, ..rest], h => Takes rest h

def Pieces.print: (pieces: List Piece) → (done: List Text) → Takes pieces Text
  | [], done => "/" ++ (done.reverse |> Text.join '/')
  | [Lit text, ..rest], done => Pieces.print rest [text, ..done]
  | [Var _ kind, ..rest], done => value => Pieces.print rest [kind.show value, ..done]
  | [Wrong _, ..rest], done => Pieces.print rest done

--| The address with its holes filled: a link to it.
def Link.to (address: Text) [auto fine: problem address = None]: Takes (pieces address) Text :=
  Pieces.print (pieces address) []

def Pieces.read: (pieces: List Piece) → List Text → Takes pieces h → Option h
  | [], [], handler => Some handler
  | [Lit text, ..rest], [segment, ..more], handler => if segment == text then Pieces.read rest more handler else None
  | [Var _ kind, ..rest], [segment, ..more], handler =>
    match kind.read segment with
      | Some value => Pieces.read rest more (handler value)
      | None => None
  | _, _, _ => None

--| The handler's answer, when a request's path fits the address.
def Address.on (address: Text)
    [auto fine: problem address = None]
    (handler: Takes (pieces address) h) (path: Text):
    Option h :=
  Pieces.read (pieces address) ((path.split '/').toList.filter (segment => ¬segment.isEmpty)) handler

test "a link" := Link.to "/parcels/{id:Nat}/events/{seq:Nat}" 7 2 == "/parcels/7/events/2"

test "a request" := Address.on "/parcels/{id:Nat}/events/{seq:Nat}" (id seq => id + seq) "/parcels/7/events/2" == Some 9
