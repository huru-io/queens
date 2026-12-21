import Std

namespace Queens

/-- Check columns in row order. Each diagonal has constant row + column
or row - column. Integer differences avoid truncated subtraction. -/
def validPlacement (cols : List Nat) : Bool :=
  let cells := cols.zipIdx
  cols.all (fun c => decide (c < cols.length)) &&
    decide cols.Nodup &&
    decide (cells.map (fun p => p.2 + p.1)).Nodup &&
    decide (cells.map (fun p => Int.ofNat p.2 - Int.ofNat p.1)).Nodup

theorem fourQueens : validPlacement [1, 3, 0, 2] = true := by decide

end Queens
