import Queens.Bounds.Edge176.Total

namespace Queens.Edge176
open Finset Links168 Audit168 Torus21 Torus21.Kind Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem payment_even (δ : ℝ) (D : Keep) (h : G) (a : Kind) (k : G) :
    payment δ D h a (-k) = payment δ D h a k := by
  have e (c : Kind) (u : G) : cut δ D c (-u) = cut δ D c u := by
    simp only [cut,mu,nu,Mask173.reflect,Complex.norm_conj]
  cases a <;> simp only [payment,mul_neg,e]

theorem account_of_spectrum (δ β : ℝ) (D : Keep) (h : G) (y : Vec) (a : Kind)
    (bill : β * ((N:ℝ) * ∑ j, (liftFn N (castTo N) (y a) j)^2) ≤
     ∑ k ∈ univ.erase (0:G), (payment δ D h a k * ‖coeff (liftFn N (castTo N) (y a)) k‖^2 +
      ((1-δ)/2) * (‖coeff (liftFn N (castTo N) (y a)) k‖ -
        ‖coeff (liftFn N (castTo N) (y a)) (2*k)‖)^2)) :
    β*N*norm2 N y a ≤ account δ D h y a := by
  rw [lifted_norm (castInj N),← mul_assoc] at bill
  exact bill

omit [NeZero N] in
theorem lifted_zero {R D : Keep} (y : Vec) (zero : ZeroOut R y)
    (sub : ∀ a, D a ⊆ axis N \ R a) (a : Kind) :
    ∀ k ∈ (D a).image (castTo N), liftFn N (castTo N) (y a) k = 0 := by
  intro k hk
  obtain ⟨i,hi,rfl⟩ := mem_image.mp hk
  obtain ⟨u,v⟩ := mem_sdiff.mp (sub a hi)
  rw [lift_apply (castInj N) _ u]
  exact zero _ _ v

#print axioms payment_even
#print axioms account_of_spectrum
#print axioms lifted_zero
end
end Queens.Edge176
