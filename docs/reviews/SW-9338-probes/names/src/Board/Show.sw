-- A function of the type `Board.Board` from the child namespace `Board.Show`.
namespace Board.Show
import Board (Board)
def Board.double (board: Board): Nat := board.size * 2
def use (board: Board): Nat := board.double
