import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Queens.Cos198

theorem taylor (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 74/1000) :
    ((628/100)*r)^2/2 - ((628/100)*r)^4/24 ≤ 1 - Real.cos (2*Real.pi*r) := by
  let x := 314/100 * r
  have xp : 0 ≤ x := by unfold x; positivity
  have xl : x ≤ 1 := by unfold x; linarith only [hi]
  have arg : 2*x ≤ 2*Real.pi*r := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d2]) lo
  have endp : 2*Real.pi*r ≤ Real.pi := by
    linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,Real.pi_pos]
  have cmp := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2*x by positivity) endp arg
  rw [Real.cos_two_mul_eq_one_sub] at cmp
  have xp3 : 0 ≤ x - x^3/6 := by
    have p := pow_le_pow_left₀ xp xl 2
    nlinarith only [mul_le_mul_of_nonneg_left p xp,xp]
  have s := pow_le_pow_left₀ xp3 (Real.sin_ge_sub_cube xp) 2
  rw [show 628/100*r = 2*x by unfold x;ring]
  linarith only [cmp,s,sq_nonneg (x^3)]

#print axioms taylor
end Queens.Cos198
