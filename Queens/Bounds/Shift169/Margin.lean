import Queens.Bounds.Shift169.Link
import Queens.Bounds.Links168.Twelve
import Queens.Bounds.Links168.Payment
import Queens.Bounds.Inverse168.Gram

namespace Queens.Shift169
open Finset Audit168 Links168 Endpoint168
noncomputable section
variable {N n k h : ℕ} {R : Keep}

theorem margin [NeZero N] (P : Fin 12 → Pair N k) (rough : 1000 < N.minFac)
    (eq : N = n+h) (rate : 1000000*k ≤ 111228*n) (pad : 5000000*h ≤ n)
    (mass form : ℝ) (nn : 0 ≤ mass)
    (mult : (∑ i, (P i).mass) = 6 * mass)
    (pay : ((N:ℝ) - 9*k - 6*h)*mass + (∑ i, (P i).energy) ≤ form) :
    59 * (n:ℝ) * mass ≤ 16000000 * form := by
  have e : (N:ℝ) = n+h := by exact_mod_cast eq
  have r : 1000000*(k:ℝ) ≤ 111228*n := by exact_mod_cast rate
  have a : 5000000*(h:ℝ) ≤ n := by exact_mod_cast pad
  have h₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nn
  have n₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) nn
  by_cases d : 1111*N ≤ 10000*k
  · have t := sum_le_sum (s := univ) (fun i _ => charge (P i) d rough)
    rw [← mul_sum, ← mul_sum,mult] at t
    linarith only [t,pay,mul_le_mul_of_nonneg_right r nn,mul_le_mul_of_nonneg_right a nn,
      congrArg (fun z => z*mass) e,h₀,n₀]
  · have d' : 10000*(k:ℝ) ≤ 1111*N := by exact_mod_cast (le_of_not_ge d)
    have t : 0 ≤ ∑ i, (P i).energy :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => posSq _ _ _
    linarith only [t,pay,mul_le_mul_of_nonneg_right d' nn,mul_le_mul_of_nonneg_right a nn,
      congrArg (fun z => z*mass) e,h₀,n₀]

theorem coercive (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R)
    (rough : 1000 < (n+h).minFac) (rate : 1000000*k ≤ 111228*n)
    (pad : 5000000*h ≤ n) : Inverse168.Margin n h R := by
  apply Inverse168.margin_of_links bal
  intro y zero
  have o : Odd ((↑(n+h : ℕ)):ℤ) := by simpa using odd
  have : NeZero (n+h) := ⟨by obtain ⟨t,ht⟩ := odd; omega⟩
  obtain ⟨P,hm,he⟩ := bundle o (fun a => (deleted bal a).1) y zero
  have mass : 0 ≤ mass4 (n+h) y := by
    have nn (a : Torus21.Kind) : 0 ≤ norm2 (n+h) y a := sum_nonneg fun _ _ => sq_nonneg _
    exact add_nonneg (add_nonneg (add_nonneg (nn _) (nn _)) (nn _)) (nn _)
  exact margin P rough rfl rate pad _ _ mass hm
    ((add_le_add le_rfl he).trans (payment odd bal y zero))

#print axioms margin
#print axioms coercive
end
end Queens.Shift169
