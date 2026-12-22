import Queens.Bounds.Poll174.Identity

namespace Queens.Signal175
open Finset Mask173 ZMod
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem square (u v : ℂ) (hu : ‖u‖ = 1) (hv : ‖v‖ = 1) (x y : ℝ) :
    2*x*u.re + 2*y*v.re ≤ 1+x^2+y^2 + 2*x*y*(u*v).re := by
  have a : u.re^2+u.im^2 = 1 := by
    simp only [sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hu,one_mul]
  have b : v.re^2+v.im^2 = 1 := by
    simp only [sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq,hv,one_mul]
  rw [Complex.mul_re]
  nlinarith only [sq_nonneg (1-x*u.re-y*v.re),sq_nonneg (x*u.im-y*v.im),
    congrArg (fun t => x^2*t) a,congrArg (fun t => y^2*t) b]

theorem signal (S : Finset G) (pos : 0 < #S) (a b : G)
    (x y : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    2*x*nu S a + 2*y*nu S b ≤ 1+x^2+y^2 + 2*x*y*nu S (a+b) := by
  let F := coeff (mask S)
  obtain ⟨u,hu,eu⟩ := Complex.exists_norm_eq_mul_self (F a)
  obtain ⟨v,hv,ev⟩ := Complex.exists_norm_eq_mul_self (F b)
  let c := fun k i : G => stdAddChar (-(i*k))
  have cn (k i : G) : ‖c k i‖ = 1 := by simp [c]
  have cs (k : G) : ∑ i ∈ S, c k i = F k := (Poll174.mask_sum S k).symm
  have ca : (∑ i ∈ S, (u*c a i).re) = ‖F a‖ := by
    rw [← Complex.re_sum,← mul_sum,cs,← eu,Complex.ofReal_re]
  have cb : (∑ i ∈ S, (v*c b i).re) = ‖F b‖ := by
    rw [← Complex.re_sum,← mul_sum,cs,← ev,Complex.ofReal_re]
  have ab : (∑ i ∈ S, (u*c a i*(v*c b i)).re) ≤ ‖F (a+b)‖ := by
    have p (i : G) : u*c a i*(v*c b i) = u*v*c (a+b) i := by
      unfold c
      rw [mul_add,neg_add,AddChar.map_add_eq_mul]
      ring
    simp_rw [p]
    rw [← Complex.re_sum,← mul_sum,cs]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,norm_mul,hu,hv,one_mul,one_mul])
  have h := sum_le_sum (s:=S) (fun i _ => square (u*c a i) (v*c b i)
    (by rw [norm_mul,hu,cn,one_mul]) (by rw [norm_mul,hv,cn,one_mul]) x y)
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,← mul_sum,← mul_sum,ca,cb,
      sum_const,nsmul_eq_mul] at h
  have np : 0 < (#S:ℝ) := by exact_mod_cast pos
  change 2*x*(‖F a‖ / #S) + 2*y*(‖F b‖ / #S) ≤ 1+x^2+y^2 + 2*x*y*(‖F (a+b)‖ / #S)
  field_simp
  linarith only [h,mul_le_mul_of_nonneg_left ab (by positivity : 0 ≤ 2*x*y)]

#print axioms signal
end
end Queens.Signal175
