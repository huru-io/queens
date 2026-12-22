import Queens.Bounds.Sinc201.Geom
import Queens.Bounds.Sinc201.Poly

namespace Queens.Sinc201
noncomputable section

theorem angle (d k j : ℕ) (big : 10000 < d)
    (size : 5000001*k ≤ 560684*d + 5000001) :
    (k:ℝ)*(Real.pi*(j:ℝ)/d) ≤ 35261/100000*(j:ℝ) := by
  have dmin : (10000:ℝ) < d := by exact_mod_cast big
  have dp : (0:ℝ) < d := by linarith only [dmin]
  have den : 5000001*(k:ℝ) ≤ 560684*(d:ℝ) + 5000001 := by exact_mod_cast size
  have ratio : (k:ℝ)/d ≤ 560684/5000001 + 1/10000 := by
    rw [div_le_iff₀ dp]
    linarith only [dmin,den]
  have upper : Real.pi*((k:ℝ)/d) ≤ 35261/100000 :=
    (mul_le_mul Real.pi_lt_d6.le ratio (by positivity) (by norm_num)).trans (by norm_num)
  exact (show (k:ℝ)*(Real.pi*(j:ℝ)/d) = Real.pi*((k:ℝ)/d)*j by ring).trans_le
    (mul_le_mul_of_nonneg_right upper (by positivity))

def lo (j : ℕ) := poly ((35261/100000*(j:ℝ))^2)

theorem magnitude (d k j : ℕ) (big : 10000 < d) (pos : 0 < k)
    (size : 5000001*k ≤ 560684*d + 5000001) (hj : 1 ≤ j) (last : j ≤ 4) :
    lo j ≤ mean d k j := by
  have dp : 0 < d := by omega
  have jp : 0 < j := hj
  have arg : 0 < (k:ℝ)*(Real.pi*(j:ℝ)/d) := by positivity
  have bound : (j:ℝ) ≤ 4 := by exact_mod_cast last
  refine (decreasing _ _ arg.le (angle d k j big size) (by linarith only [bound])).trans ?_
  exact (mul_le_mul_iff_right₀ arg).mp ((sin7 arg.le).trans (lower_mean d k j dp pos jp))

theorem menu (d k : ℕ) (big : 10000 < d) (pos : 0 < k)
    (size : 5000001*k ≤ 560684*d + 5000001) :
    (∀ j : ℕ, 1 ≤ j → j ≤ 4 → 682/1000 < mean d k j) ∧
    3422/1000 < mean d k 1 + mean d k 2 + mean d k 3 + mean d k 4 := by
  have m := fun j => magnitude d k j big pos size
  constructor
  · intro j start last
    refine lt_of_lt_of_le ?_ (m j start last)
    have jj : j = 1 ∨ j = 2 ∨ j = 3 ∨ j = 4 := by omega
    rcases jj with rfl|rfl|rfl|rfl <;> norm_num [lo,poly]
  · refine lt_of_lt_of_le ?_ (add_le_add (add_le_add (add_le_add
      (m 1 (by decide) (by decide)) (m 2 (by decide) (by decide)))
      (m 3 (by decide) (by decide))) (m 4 (by decide) (by decide)))
    norm_num [lo,poly]

#print axioms angle
#print axioms magnitude
#print axioms menu
end
end Queens.Sinc201
