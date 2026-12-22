import Queens.Bounds.Fourier171.Gaps
import Queens.Bounds.Fourier171.Endpoint

namespace Queens.Fourier171
open Finset
noncomputable section

/-- Retain the mismatch term when capping the diagonal losses. -/
theorem mismatch (x y μ : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    min (1-μ) (177/1000) * (x^2+y^2) + 823/1000 * (x-y)^2 ≤
      x^2+y^2-2*μ*x*y := by
  rcases le_total (1-μ) (177/1000) with e|e
  · rw [min_eq_left e]
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (x-y))]
  · rw [min_eq_right e]
    linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg hx hy)]

theorem mixed {ι : Type} [Fintype ι] (p : Equiv.Perm ι) (x y : ι → ℝ) :
    (∑ i, (x i - x (p i))^2) + (∑ i, (y i - y (p i))^2) ≤
      4 * (∑ i, ((x i - y i)^2 + (x (p i) - y i)^2)) := by
  have e (a b c : ℝ) : (a-b)^2 ≤ 2*((a-c)^2+(b-c)^2) := by
    linarith only [sq_nonneg (a+b-2*c)]
  have f := sum_le_sum (s := univ) (fun i _ => e (x i) (x (p i)) (y i))
  have g := sum_le_sum (s := univ) (fun i _ => e (y i) (y (p i)) (x (p i)))
  have h := Equiv.sum_comp p (fun i => (y i-x i)^2)
  change (∑ i, (y (p i)-x (p i))^2) = _ at h
  rw [← mul_sum,sum_add_distrib] at f g
  rw [h] at g
  have r : (∑ i, (y i-x (p i))^2) = ∑ i, (x (p i)-y i)^2 :=
    sum_congr rfl fun _ _ => by ring
  have s : (∑ i, (y i-x i)^2) = ∑ i, (x i-y i)^2 :=
    sum_congr rfl fun _ _ => by ring
  rw [r,s] at g
  rw [sum_add_distrib]
  linarith only [f,g]

/-- Arbitrary supplied loss order. It suffices that each prefix pays its target. -/
theorem prefixes {x : ℕ → ℝ} (hx : Antitone x) (hnn : ∀ i, 0 ≤ x i)
    (d : ℕ → ℝ) {n : ℕ}
    (pay : ∀ m ≤ n, ∑ i ∈ range m, loss i ≤ ∑ i ∈ range m, d i) :
    ∑ i ∈ range n, loss i * (x i)^2 ≤ ∑ i ∈ range n, d i * (x i)^2 := by
  let a := fun i => d i - loss i
  have nonneg (m) (hm : m ≤ n) : 0 ≤ ∑ i ∈ range m, a i := by
    unfold a
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (pay m hm)
  have t (m) (hm : m ≤ n) :
      (∑ i ∈ range m, a i) * (x m)^2 ≤ ∑ i ∈ range m, a i * (x i)^2 := by
    induction m with
    | zero => simp
    | succ m ih =>
      have step := pow_le_pow_left₀ (hnn (m+1)) (hx (show m ≤ m+1 by omega)) 2
      refine le_trans (mul_le_mul_of_nonneg_left step (nonneg _ hm)) ?_
      rw [sum_range_succ,sum_range_succ,add_mul]
      exact add_le_add (ih (by omega)) le_rfl
  have g := (mul_nonneg (nonneg n le_rfl) (sq_nonneg (x n))).trans (t n le_rfl)
  simp only [a,sub_mul,sum_sub_distrib,sub_nonneg] at g
  exact g

/-- Conditional endpoint estimate after sorting magnitudes on frequency pairs.
The factor two restores both signs. -/
theorem ranked {n : ℕ} (hn : 10 ≤ n) (ν x d : ℕ → ℝ) (p : ℕ → ℕ)
    (hx : Antitone x) (hnn : ∀ i, 0 ≤ x i) (cuts : Crossings n p)
    (pay : ∀ m ≤ n, ∑ i ∈ range m, loss i ≤ ∑ i ∈ range m, d i)
    (h : Caps ν n) (z : ℝ) (cancel : |z| ≤ 2 * ∑ i ∈ range n, ν i*x i) :
    beta * (z^2 + 2 * ∑ i ∈ range n, (x i)^2) ≤
      2 * ((∑ i ∈ range n, d i * (x i)^2) + weight * ∑ i ∈ range n, (x i-x (p i))^2) :=
  (endpoint ν x hn h z cancel).trans (mul_le_mul_of_nonneg_left
    (add_le_add (prefixes hx hnn d pay) (mul_le_mul_of_nonneg_left
      (gradient cuts hx) weight_pos.le)) (by norm_num))

/-- Scalar transfer only. The dense branch must supply the Fourier estimate
for the actual physical system. The sparse branch only needs the baseline. -/
theorem margin {n k h : ℕ} (rate : 10000000*k ≤ 1118115*n)
    (pad : 5000000*h ≤ n) (mass form : ℝ) (nn : 0 ≤ mass)
    (base : ((n:ℝ) - 9*k - 5*h) * mass ≤ form)
    (dense : 1111*(n+h) ≤ 10000*k →
      ((n:ℝ) - (9-beta)*k - 5*h) * mass ≤ form) :
    59 * (n:ℝ) * mass ≤ 16000000 * form := by
  have a : 5000000*(h:ℝ) ≤ n := by exact_mod_cast pad
  have b : 10000000*(k:ℝ) ≤ 1118115*n := by exact_mod_cast rate
  have n0 := mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) nn
  by_cases t : 1111*(n+h) ≤ 10000*k
  · have f := dense t
    unfold beta at f
    linarith only [f,n0,mul_le_mul_of_nonneg_right a nn,mul_le_mul_of_nonneg_right b nn]
  · have f : 10000*(k:ℝ) ≤ 1111*((n:ℝ)+h) := by exact_mod_cast (le_of_not_ge t)
    linarith only [base,n0,mul_le_mul_of_nonneg_right a nn,mul_le_mul_of_nonneg_right f nn]

#print axioms mismatch
#print axioms mixed
#print axioms prefixes
#print axioms ranked
#print axioms margin
end
end Queens.Fourier171
