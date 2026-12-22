import Queens.Bounds.Fifth198.Minor
namespace Queens.Fifth198
open Finset Mask173 Layer186 Prefix183 ZMod
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem step (a b x : G) :
    Real.cos (phase (b+a) x) + Real.cos (phase (b-a) x) =
      2* Real.cos (phase a x)* Real.cos (phase b x) := by
  simp only [← character]
  rw [show -(x*(b+a)) = -(x*b) + -(x*a) by ring,
    show -(x*(b-a)) = -(x*b) + -(-(x*a)) by ring,
    AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj _ (-(x*a))]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem expansion (a x : G) :
    H (1-Real.cos (phase a x)) =
      5*(1-Real.cos (phase a x)) + 6*(1-Real.cos (phase (2*a) x)) +
      6*(1-Real.cos (phase (3*a) x)) + 6*(1-Real.cos (phase (4*a) x)) +
      7*(1-Real.cos (phase (5*a) x)) := by
  have h3 := step a (2*a) x
  have h4 := step a (3*a) x
  have h5 := step a (4*a) x
  rw [show 2*a+a=3*a by ring,show 2*a-a=a by ring] at h3
  rw [show 3*a+a=4*a by ring,show 3*a-a=2*a by ring] at h4
  rw [show 4*a+a=5*a by ring,show 4*a-a=3*a by ring] at h5
  rw [H,eq_sub_of_add_eq h5,eq_sub_of_add_eq h4,eq_sub_of_add_eq h3,twice,Real.cos_two_mul]
  ring

theorem energy5 (S : Finset G) (pos : 0 < S.card) (a : G) :
    (∑ x, (differences S x : ℝ) * H (1-Real.cos (phase a x))) / (S.card:ℝ)^2 =
      5*(1-nu S a^2) + 6*(1-nu S (2*a)^2) + 6*(1-nu S (3*a)^2) +
      6*(1-nu S (4*a)^2) + 7*(1-nu S (5*a)^2) := by
  simp only [← energy S pos,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [expansion]
  ring

theorem heavy (u v w x y : ℝ)
    (h : 1002/100 ≤ 5*(1-u^2)+6*(1-v^2)+6*(1-w^2)+6*(1-x^2)+7*(1-y^2)) :
    u+v+w+x+y < 4104/1000 := by
  nlinarith only [h,sq_nonneg (5*u-487/100),sq_nonneg (6*v-487/100),
    sq_nonneg (6*w-487/100),sq_nonneg (6*x-487/100),sq_nonneg (7*y-487/100)]

#print axioms step
#print axioms expansion
#print axioms energy5
#print axioms heavy
end
end Queens.Fifth198
