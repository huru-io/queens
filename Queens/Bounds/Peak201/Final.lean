import Queens.Bounds.Peak201.Energy
import Queens.Bounds.Peak201.Layers

namespace Queens.Peak201
open Finset Mask173 Prefix183
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- No activity hypothesis or generator hypothesis. -/
theorem peak (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N)
    (a : G) (ha : a ≠ 0) :
    nu S a + nu S (2*a) + nu S (3*a) + nu S (4*a) < 3436/1000 := by
  have pos : 0 < S.card := by have := NeZero.pos N; omega
  apply heavy
  rw [← energy4 S pos a]
  have den : (560684:ℝ)*N ≤ 5000001*S.card := by exact_mod_cast dense
  have h := layers S 10000 (560684/5000001) (by decide) rough.le (by norm_num)
    (by linarith only [den]) small (range 200000) (window a) delta
    (fun x => H (1 - Real.cos (Layer186.phase a x))) delta_pos
    (fun x => pointwise a x 200000 le_rfl)
  exact (enough rough a ha).trans (by simpa only [Layer186.value,Nat.cast_ofNat] using h)

#print axioms peak
end
end Queens.Peak201
