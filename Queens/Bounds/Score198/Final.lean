import Queens.Bounds.Score198.Arithmetic
import Queens.Bounds.Fifth198.Final
namespace Queens.Score198
open Finset Connect192
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- The threshold includes equality. No angular or finite enumeration hypothesis. -/
theorem no_five (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) : #(active S) ≠ 10 := by
  intro five
  exact impossible rough S dense high five (arithmetic N) (Fifth198.five S rough dense small)

/-- Exactly four pairs up to sign, at most two freely chosen. -/
theorem four (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) :
    #(active S) = 8 ∧ ∃ k ≤ 2, Built (active S) k := by
  have n := (Six192.four_or_five rough S dense small high).resolve_right
    (no_five rough S dense small high)
  exact ⟨n,Six192.four_two rough S dense small high n⟩

#print axioms no_five
#print axioms four
end
end Queens.Score198
