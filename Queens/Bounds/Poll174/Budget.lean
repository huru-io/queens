import Queens.Bounds.Poll174.Identity
import Queens.Bounds.Poll174.Cap

namespace Queens.Poll174
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Fourth-moment bound on the actual mask, with both signs and zero included. -/
theorem full (S : Finset G) (rough : 1000 < N.minFac)
    (dense : 1111*N ≤ 10000*S.card) (small : 2*S.card ≤ N) :
    (∑ k, nu S k ^ 4) ≤ 3001/500 := by
  have pos := NeZero.pos N
  have kp : 0 < (#S:ℝ) := by exact_mod_cast (show 0 < #S by omega)
  simp only [nu,div_pow,← sum_div,fourth]
  rw [div_le_iff₀ (by positivity)]
  have r : 500*(N:ℝ)*((∑ x, (rep S S x)^2 : ℕ):ℝ) ≤ 3001*(#S:ℝ)^4 := by
    exact_mod_cast raw S rough dense small
  linarith only [r]

/-- Arbitrary ranking of opposite nonzero pairs. -/
theorem budget {m : ℕ} (unit : IsUnit (2:G)) (l : ℕ → G) (P : Pairs l m)
    (S : Finset G) (rough : 1000 < N.minFac)
    (dense : 1111*N ≤ 10000*S.card) (small : 2*S.card ≤ N) :
    (∑ i ∈ range m, nu S (l i)^4) ≤ 2501/1000 := by
  have pos := NeZero.pos N
  have nz : (#S:ℝ) ≠ 0 := by exact_mod_cast (show #S ≠ 0 by omega)
  have z : nu S 0 = 1 := by rw [nu,maskZero,Complex.norm_natCast,div_self nz]
  have e := sum_erase_add univ (fun k => nu S k ^ 4) (mem_univ (0:G))
  have sym (k : G) : nu S (-k)^4 = nu S k^4 := by
    simp only [nu,Mask173.reflect,Complex.norm_conj]
  rw [pairSum unit l P _ sym,z,one_pow] at e
  linarith only [e,full S rough dense small]

#print axioms full
#print axioms budget
end
end Queens.Poll174
