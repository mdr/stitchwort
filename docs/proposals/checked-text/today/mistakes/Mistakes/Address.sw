--| Meant to be refused: the likeliest mistakes with an address today.
namespace Mistakes.Address

import Std (Nat, Option, Text)
import Today.Address (Address, Link)

-- 1. A kind that doesn't exist (`nat` for `Nat`).
def badKind: Option Nat := Address.on "/parcels/{id:nat}" (id => id + 1) "/parcels/7"

-- 2. A brace left open.
def openBrace: Text := Link.to "/parcels/{id"

-- 3. Two holes, and a handler that takes one.
def tooFew: Option Nat := Address.on "/parcels/{id:Nat}/events/{seq:Nat}" (id => id + 1) "/parcels/7/events/2"

-- 4. A hole with no kind is text, and the handler wants a number.
def wrongType: Option Nat := Address.on "/parcels/{id}" (id => id + 1) "/parcels/7"
