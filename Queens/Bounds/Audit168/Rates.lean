import Queens.Bounds.Audit168.Padding
import Mathlib.Data.Real.Archimedean

namespace Queens.Audit168
open Torus21

theorem rates (ρ : ℝ) (_r0 : 0 ≤ ρ) (r1 : ρ < 1/9) :
    ∃ (σ U : ℝ) (M : ℕ), 0 < σ ∧ 0 < U ∧
      ∀ n k : ℕ, M ≤ n → (k:ℝ) ≤ ρ * n →
        ∃ h : ℕ, Odd ((n:ℤ)+h) ∧ 0 < (n:ℤ)-9*k-5*h ∧
          (n:ℝ) ≤ U * ((n:ℝ)-9*k-5*h) ∧ σ * ((n:ℝ)-k+h) ≤ h := by
  let d := (1-9*ρ)/20
  have hd : 0 < d := by unfold d; linarith
  obtain ⟨M,hM⟩ := exists_nat_gt (2/d)
  refine ⟨d/2,1/(10*d),M,by positivity,by positivity,?_⟩
  intro n k hn rate
  have dn : 2 < d*n := by
    have h := (div_lt_iff₀ hd).mp (hM.trans_le (by exact_mod_cast hn : (M:ℝ) ≤ n))
    linarith
  have np : 0 < (n:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonneg_of_nonpos hd.le h]
  let a := ⌈d*n⌉₊
  obtain ⟨h,ho,lo,hi⟩ : ∃ h : ℕ, Odd ((n:ℤ)+h) ∧ a ≤ h ∧ h ≤ a+1 := by
    by_cases e : ((n:ℤ)+a)%2 = 1
    · exact ⟨a,⟨((n:ℤ)+a)/2,by omega⟩,le_rfl,by omega⟩
    · exact ⟨a+1,⟨((n:ℤ)+a+1)/2,by omega⟩,by omega,le_rfl⟩
  have l : d*n ≤ (h:ℝ) := (Nat.le_ceil _).trans (by exact_mod_cast lo)
  have u : (h:ℝ) ≤ 2*(d*n) := by
    have ha : (a:ℝ) < d*n+1 := Nat.ceil_lt_add_one (by positivity)
    have : (h:ℝ) ≤ (a:ℝ)+1 := by exact_mod_cast hi
    linarith
  have dn' : d * n = ((n:ℝ) - 9 * (ρ*n)) / 20 := by unfold d; ring
  have ng : (10*d)*n ≤ (n:ℝ)-9*k-5*h := by linarith
  have gp : 0 < (n:ℝ)-9*k-5*h := by linarith
  have hp : (h:ℝ) ≤ n := by linarith [mul_nonneg _r0 np.le]
  refine ⟨h,ho,?_,?_,?_⟩
  · exact_mod_cast gp
  · rw [div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  · have b := mul_le_mul_of_nonneg_left hp hd.le
    linarith [mul_nonneg hd.le (Nat.cast_nonneg (α:=ℝ) k)]

#print axioms rates
end Queens.Audit168
