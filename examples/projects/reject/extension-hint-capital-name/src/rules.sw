namespace Rules
import Std (List, Nat)
import Shelves (Shelf)
def Shelf.Tidy (shelf: Shelf): Prop := shelf.boxes = []
def Shelf.small (shelf: Shelf): Nat := shelf.boxes.length
