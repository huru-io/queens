import Queens.Bounds.Sinc201.Defs
namespace Queens.Sinc201
noncomputable section

private theorem lower (f : ℝ → ℝ) (hf : Differentiable ℝ f)
    (hz : f 0 = 0) (der : ∀ t, 0 ≤ t → 0 ≤ deriv f t) {x : ℝ} (hx : 0 ≤ x) :
    0 ≤ f x := by
  have hmono : MonotoneOn f (Set.Ici 0) :=
    monotoneOn_of_deriv_nonneg (convex_Ici 0) hf.continuous.continuousOn hf.differentiableOn
      (fun t ht => der t (interior_subset ht))
  exact hz ▸ hmono (by simp) hx hx

theorem cos4 {x : ℝ} (hx : 0 ≤ x) :
    Real.cos x ≤ 1 - x^2/2 + x^4/24 := by
  apply sub_nonneg.mp
  apply lower (fun t => 1 - t^2/2 + t^4/24 - Real.cos t) (by fun_prop) (by simp) _ hx
  intro t ht
  simp (disch := fun_prop)
  linarith only [Real.sin_ge_sub_cube ht]

theorem sin5 {x : ℝ} (hx : 0 ≤ x) :
    Real.sin x ≤ x - x^3/6 + x^5/120 := by
  apply sub_nonneg.mp
  apply lower (fun t => t - t^3/6 + t^5/120 - Real.sin t) (by fun_prop) (by simp) _ hx
  intro t ht
  simp (disch := fun_prop)
  linarith only [cos4 ht]

theorem cos6 {x : ℝ} (hx : 0 ≤ x) :
    1 - x^2/2 + x^4/24 - x^6/720 ≤ Real.cos x := by
  apply sub_nonneg.mp
  apply lower (fun t => Real.cos t - (1 - t^2/2 + t^4/24 - t^6/720)) (by fun_prop) (by simp) _ hx
  intro t ht
  simp (disch := fun_prop)
  linarith only [sin5 ht]

def poly (t : ℝ) := 1 - t/6 + t^2/120 - t^3/5040

theorem sin7 {x : ℝ} (hx : 0 ≤ x) : x*poly (x^2) ≤ Real.sin x := by
  rw [show x*poly (x^2) = x - x^3/6 + x^5/120 - x^7/5040 by unfold poly;ring]
  apply sub_nonneg.mp
  apply lower (fun t => Real.sin t - (t - t^3/6 + t^5/120 - t^7/5040)) (by fun_prop) (by simp) _ hx
  intro t ht
  simp (disch := fun_prop)
  linarith only [cos6 ht]

theorem decreasing (x y : ℝ) (hx : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 2) :
    poly (y^2) ≤ poly (x^2) := by
  have le := pow_le_pow_left₀ hx h 2
  have top := pow_le_pow_left₀ (hx.trans h) hy 2
  have f : 0 ≤ 1/6 - (x^2+y^2)/120 + ((x^2)^2 + x^2*y^2 + (y^2)^2)/5040 := by
    nlinarith only [top, le, sq_nonneg (x^2), sq_nonneg (y^2), mul_nonneg (sq_nonneg x) (sq_nonneg y)]
  unfold poly
  linarith only [mul_nonneg (sub_nonneg.mpr le) f]

#print axioms sin7
#print axioms decreasing
end
end Queens.Sinc201
