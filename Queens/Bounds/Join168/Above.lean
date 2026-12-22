import Queens.Bounds.Links168.Twelve
import Queens.Bounds.Links168.Payment
import Queens.Bounds.Inverse168.Gram

namespace Queens.Join168
open Finset Audit168 Links168 Endpoint168
noncomputable section
variable {N n k h : ℕ} {R : Keep}

/-- Use the actual density near the critical value in the same translation estimate. -/
theorem sharper [NeZero N] (p : Pair N k) (dense : 111*N ≤ 1000*k)
    (rough : 20 < N.minFac) :
    12321 * (N:ℝ) * p.mass ≤ 12800000000 * p.energy := by
  have hh := link p.S p.Z p.W (by rw [p.size]; omega) rough
    (p.left.trans p.size.symm) (p.right.trans p.size.symm) p.f p.g p.hz p.hw
  rw [p.size] at hh
  change (k:ℝ)^2 * p.mass ≤ 12800 * N * p.energy at hh
  have den : 111*(N:ℝ) ≤ 1000*k := by exact_mod_cast dense
  have m : 0 ≤ p.mass :=
    add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have lo : (111*(N:ℝ))^2 ≤ (1000*(k:ℝ))^2 := by gcongr
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh,mul_le_mul_of_nonneg_right lo m]

theorem margin [NeZero N] (P : Fin 12 → Pair N k) (rough : 20 < N.minFac)
    (eq : N = n+h) (rate : 10000000*k ≤ 1111112*n) (pad : 5000000*h ≤ n)
    (mass form : ℝ) (nn : 0 ≤ mass)
    (mult : (∑ i, (P i).mass) = 6 * mass)
    (pay : ((N:ℝ) - 9*k - 6*h)*mass + (∑ i, (P i).energy) ≤ form) :
    59 * (n:ℝ) * mass ≤ 16000000 * form := by
  have e : (N:ℝ) = n+h := by exact_mod_cast eq
  have r : 10000000*(k:ℝ) ≤ 1111112*n := by exact_mod_cast rate
  have a : 5000000*(h:ℝ) ≤ n := by exact_mod_cast pad
  have h₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nn
  have n₀ := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) nn
  by_cases d : 111*N ≤ 1000*k
  · have t := sum_le_sum (s := univ) (fun i _ => sharper (P i) d rough)
    rw [← mul_sum, ← mul_sum,mult] at t
    linarith only [t,pay,mul_le_mul_of_nonneg_right r nn,mul_le_mul_of_nonneg_right a nn,
      congrArg (fun z => z*mass) e,h₀,n₀]
  · have d' : 1000*(k:ℝ) ≤ 111*N := by exact_mod_cast (le_of_not_ge d)
    have t : 0 ≤ ∑ i, (P i).energy :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => posSq _ _ _
    linarith only [t,pay,mul_le_mul_of_nonneg_right d' nn,mul_le_mul_of_nonneg_right a nn,
      congrArg (fun z => z*mass) e,h₀,n₀]

theorem coercive (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R)
    (rough : 20 < (n+h).minFac) (rate : 10000000*k ≤ 1111112*n)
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

#print axioms sharper
#print axioms margin
#print axioms coercive
end
end Queens.Join168
