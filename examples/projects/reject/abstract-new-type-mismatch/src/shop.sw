-- The errors name the types' functions, never `.value` or the constructor,
-- which are hidden here; a `Boxed` can't be made at all, so nothing is said.
namespace Shop
import Labels (Boxed, Code, Label)
import Std (Nat, Secret, Text)

def shown (label: Label): Text := label

def made (text: Text): Label := text

def written: Label := "tea"

def password (secret: Secret): Text := secret

def kept (text: Text): Secret := text

def items (boxed: Boxed Nat): List Nat := boxed

def boxed (items: List Nat): Boxed Nat := items

def code (text: Text): Code := text

def line (code: Code): Text := code

def literal: Code := "tea"
