import Queens.Bounds.Realize201.Final
import Queens.Bounds.Peak201.Final

namespace Queens.Realize201
open Finset Mask173 Connect192 FourMass198
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem upper (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N) :
    excess S < 2*(708/1000) := by
  by_contra! h
  obtain ⟨a,nz,v⟩ := (threshold rough S dense small (708/1000) (by norm_num)).mp h
  unfold four at v
  linarith only [v,Peak201.peak S rough dense small a nz]

/-- Optimizing over masks as well as generators removes the cutoff on z. -/
theorem optimal (rough : 10000 < N.minFac) (z : ℝ) :
    (∀ S : Finset G, 560684*N ≤ 5000001*#S → 2*#S ≤ N → excess S ≤ 2*z) ↔
    (∀ S : Finset G, 560684*N ≤ 5000001*#S → 2*#S ≤ N →
      ∀ a : G, a ≠ 0 → four S a ≤ z+2728/1000) := by
  constructor
  · intro bound S d s a nz
    linarith only [below rough S a nz,bound S d s]
  intro bound S d s
  have low : 694/1000 < z := by
    have hn : 1 < N := by
      have h : N ≠ 1 := by intro e; simp [e] at rough
      have := NeZero.pos N
      omega
    have : Fact (1 < N) := ⟨hn⟩
    obtain ⟨d',s',hi,_⟩ := realize rough (1:G) one_ne_zero
    obtain ⟨a,nz,v⟩ := (threshold rough _ d' s' (excess (witness (1:G))/2)
      (by linarith only [hi])).mp (by linarith)
    linarith only [v,hi,bound _ d' s' a nz]
  by_contra! hi
  obtain ⟨a,nz,v⟩ := (threshold rough S d s (excess S/2)
    (by linarith only [low,hi])).mp (by linarith)
  linarith only [v,hi,bound S d s a nz]

#print axioms upper
#print axioms optimal
end
end Queens.Realize201
