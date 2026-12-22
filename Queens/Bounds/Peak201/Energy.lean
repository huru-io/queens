import Queens.Bounds.Peak201.Level
namespace Queens.Peak201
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
      63*(1-Real.cos (phase a x)) + 68*(1-Real.cos (phase (2*a) x)) +
      72*(1-Real.cos (phase (3*a) x)) + 81*(1-Real.cos (phase (4*a) x)) := by
  have h3 := step a (2*a) x
  have h4 := step a (3*a) x
  rw [show 2*a+a=3*a by ring,show 2*a-a=a by ring] at h3
  rw [show 3*a+a=4*a by ring,show 3*a-a=2*a by ring] at h4
  rw [H,eq_sub_of_add_eq h4,eq_sub_of_add_eq h3,twice,Real.cos_two_mul]
  ring

theorem energy4 (S : Finset G) (pos : 0 < S.card) (a : G) :
    (∑ x, (differences S x : ℝ) * H (1-Real.cos (phase a x))) / (S.card:ℝ)^2 =
      63*(1-nu S a^2) + 68*(1-nu S (2*a)^2) + 72*(1-nu S (3*a)^2) +
      81*(1-nu S (4*a)^2) := by
  simp only [← energy S pos,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [expansion]
  ring

theorem heavy (u v w x : ℝ)
    (h : 76196/1000 ≤ 63*(1-u^2)+68*(1-v^2)+72*(1-w^2)+81*(1-x^2)) :
    u+v+w+x < 3436/1000 := by
  nlinarith only [h,sq_nonneg (63*u-6048/100),sq_nonneg (68*v-6048/100),
    sq_nonneg (72*w-6048/100),sq_nonneg (81*x-6048/100)]

#print axioms expansion
#print axioms energy4
#print axioms heavy
end
end Queens.Peak201
