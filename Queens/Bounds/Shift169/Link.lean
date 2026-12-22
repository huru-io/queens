import Queens.Bounds.Shift169.Seven
import Queens.Bounds.Shift169.Mass
import Queens.Bounds.Shift169.Layer
import Queens.Bounds.Endpoint168.Bundle

namespace Queens.Shift169
open Finset Endpoint168
noncomputable section
variable {N k : ℕ} [NeZero N]

theorem charge (p : Pair N k) (dense : 1111*N ≤ 10000*k) (rough : 1000 < N.minFac) :
    5434 * (k:ℝ) * p.mass ≤ 3430000 * p.energy := by
  let E := allCost p.f p.g
  have ep : 0 ≤ E := sum_nonneg fun _ _ => posSq _ _ _
  have np : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  let M := 2*E/N
  have hM : 0 ≤ M := by unfold M; positivity
  have top (x : ZMod N) (_ : x ∈ univ) : distSq p.f p.g x ≤ M := by
    rw [show M = 2*E/N from rfl,le_div_iff₀ np,mul_comm]
    exact twice p.f p.g x
  have ht := layer_slack univ p.S (distSq p.f p.g) (fun u => 49 * distSq p.f p.g u)
    (fun _ _ => posSq _ _ _) (fun _ _ => mul_nonneg (by norm_num) (posSq _ _ _))
    (2283*N/10000) M top hM (tail rough p.f p.g p.S (by rwa [p.size]))
  rw [← mul_sum] at ht
  change E ≤ 7*(49*p.energy) + _ at ht
  have count : 10000 * ((2283*N/10000:ℕ):ℝ) ≤ 2283*(N:ℝ) := by
    exact_mod_cast (show 10000*(2283*N/10000) ≤ 2283*N by omega)
  have me : (N:ℝ)*M = 2*E := by unfold M;rw [mul_comm];exact div_mul_cancel₀ _ np.ne'
  have z := from_zeros p.f p.g p.Z p.W p.hz p.hw
  rw [p.left,p.right,← mul_add] at z
  change (k:ℝ)*p.mass ≤ E at z
  linarith only [z,ht,mul_le_mul_of_nonneg_right count hM,me]

#print axioms charge
end
end Queens.Shift169
