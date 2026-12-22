import Queens.Bounds.Mask173.Transform
import Queens.Bounds.Poll174.Counts

namespace Queens.Poll174
open Finset ZMod Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem mask_sum (S : Finset G) (k : G) :
    coeff (mask S) k = ∑ a ∈ S, stdAddChar (-(a*k)) := by
  rw [coeff,dft_apply]
  let f := fun j : G => stdAddChar (-(j*k)) • (mask S j : ℂ)
  have e : ∑ j ∈ S, f j = ∑ j, f j := by
    apply sum_subset (subset_univ S)
    intro j _ h
    simp [f,mask,h]
  refine e.symm.trans ?_
  apply sum_congr rfl
  intro a ha
  simp [f,mask,ha,smul_eq_mul]

/-- Both representations and masks use the unnormalized forward transform. -/
theorem convolution (A B : Finset G) (k : G) :
    coeff (fun x => (rep A B x : ℝ)) k = coeff (mask A) k * coeff (mask B) k := by
  rw [mask_sum A, sum_mul, coeff, dft_apply]
  have conv (x : G) : ((rep A B x : ℝ) : ℂ) = ∑ a ∈ A, (mask B (x-a) : ℂ) := by
    simp only [rep, Nat.cast_sum, Complex.ofReal_sum]
    apply sum_congr rfl
    intro a _
    by_cases h : x-a ∈ B <;> simp [mask,h]
  simp only [conv,smul_eq_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro a _
  rw [← Equiv.sum_comp (Equiv.addRight a) (fun x : G =>
    stdAddChar (-(x*k)) * (mask B (x-a) : ℂ))]
  rw [coeff,dft_apply,mul_sum]
  apply sum_congr rfl
  intro b _
  simp only [Equiv.coe_addRight, add_sub_cancel_right,add_mul,neg_add,
    AddChar.map_add_eq_mul,smul_eq_mul]
  ring

/-- Parseval applied to the sum histogram counts additive quadruples. -/
theorem fourth (S : Finset G) :
    ∑ k, ‖coeff (mask S) k‖^4 = (N:ℝ) * ((∑ x, (rep S S x)^2 : ℕ) : ℝ) := by
  have e := parseval (fun x => (rep S S x : ℝ))
  simp only [convolution,← sq,norm_pow,← pow_mul] at e
  push_cast
  exact e

#print axioms convolution
#print axioms fourth
end
end Queens.Poll174
