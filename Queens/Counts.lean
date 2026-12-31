import Std

namespace Queens.Counts

/-- Side, labelled legal five-sets, half-turn fixed, quarter-turn fixed,
and orbits under the eight symmetries. See Tests/counts.py for the labelled totals. -/
structure Record where
  side : Nat
  labelled : Nat
  half : Nat
  quarter : Nat
  orbits : Nat

def records : List Record := [
  ⟨25, 190849299076, 26116, 132, 23856165682⟩,
  ⟨26, 299547508728, 0, 0, 37443438591⟩,
  ⟨27, 461105824676, 37324, 156, 57638232789⟩,
  ⟨28, 697264240408, 0, 0, 87158030051⟩]

/-- Check the orbit arithmetic assuming the recorded fixed counts and no
reflection-fixed legal five-sets. This does not verify search coverage. -/
def balanced (r : Record) : Bool :=
  r.labelled + r.half + 2 * r.quarter == 8 * r.orbits
/-- This checks the orbit arithmetic and the sum of the listed placement counts for sides 25 through 28, taking the counts as input. -/
theorem certificate :
    records.map Record.side = [25, 26, 27, 28] ∧
    records.all balanced = true ∧
    (records.map Record.labelled).sum = 1648766872888 := by decide

end Queens.Counts
