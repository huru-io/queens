import Queens.Bounds.Sinc201.Defs
namespace Queens.Sinc201
noncomputable section

def step (x : ℝ) := Complex.exp (↑(-(2*x)) * Complex.I)

theorem step_norm (x : ℝ) :
    ‖step x - 1‖ = 2*|Real.sin x| := by
  have p := Complex.norm_sub_one_sq_eq_of_norm_eq_one
    (show ‖step x‖ = 1 from Complex.norm_exp_ofReal_mul_I _)
  rw [step,Complex.exp_ofReal_mul_I_re,Real.cos_neg,Real.cos_two_mul_eq_one_sub] at p
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [mul_pow, sq_abs, step]
  linarith only [p]

theorem step_pow (x : ℝ) (i : ℕ) :
    step x ^ i = step ((i:ℝ)*x) := by
  unfold step
  rw [← Complex.exp_nat_mul]
  congr 1
  push_cast
  ring

theorem wave_pow (d j i : ℕ) :
    wave d j i = step (Real.pi*(j:ℝ)/d) ^ i := by
  rw [wave,step_pow,step]
  congr 3
  ring

theorem exact_norm (d k j : ℕ) :
    ‖∑ i ∈ Finset.range k, wave d j i‖ * |Real.sin (Real.pi*(j:ℝ)/d)| =
      |Real.sin ((k:ℝ)*(Real.pi*(j:ℝ)/d))| := by
  let x := Real.pi*(j:ℝ)/d
  have e := congrArg (fun z : ℂ => ‖z‖) (geom_sum_mul (step x) k)
  simp only [norm_mul,step_pow x k,step_norm] at e
  simp only [wave_pow]
  unfold x at e
  linarith only [e]

theorem lower_mean (d k j : ℕ) (hd : 0 < d) (hk : 0 < k) (hj : 0 < j) :
    Real.sin ((k:ℝ)*(Real.pi*(j:ℝ)/d)) ≤
      ((k:ℝ)*(Real.pi*(j:ℝ)/d))*mean d k j := by
  refine (le_abs_self _).trans ?_
  rw [← exact_norm,mean]
  have h := mul_le_mul_of_nonneg_left (Real.abs_sin_le_abs (x := Real.pi*(j:ℝ)/d))
    (norm_nonneg (∑ i ∈ Finset.range k, wave d j i))
  rw [abs_of_pos (show 0 < Real.pi*(j:ℝ)/d by positivity)] at h
  exact h.trans_eq (by field_simp)

#print axioms step_norm
#print axioms wave_pow
#print axioms exact_norm
#print axioms lower_mean
end
end Queens.Sinc201
