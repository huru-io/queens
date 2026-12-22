import Queens.Bounds.Inverse168.Matrix

namespace Queens.Inverse168
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]
variable {A : ι → ι → ℝ} {n m C : ℝ}

/-- Completing a square bounds total solution mass without square roots. -/
theorem budget (hn : 0 < n) (hc : 0 < C) (bound : Coercive A n C)
    {y : ι → ℝ} (eq : ∀ i, act A y i = 1) :
    n * (∑ i, y i) ≤ C * (Fintype.card ι:ℝ) := by
  have main : n * mass y ≤ C * (∑ i, y i) := by
    simpa only [form,eq,mul_one] using bound y
  have sq : 0 ≤ n^2 * mass y - (2*C*n) * (∑ i, y i) + (Fintype.card ι:ℝ) * C^2 := by
    have h : 0 ≤ ∑ i, (n^2*(y i)^2 - 2*C*n*y i + C^2) := by
      apply sum_nonneg
      intro i _
      linarith only [sq_nonneg (n*y i-C)]
    rw [sum_add_distrib,sum_sub_distrib,← mul_sum,← mul_sum,sum_const,
      card_univ,nsmul_eq_mul] at h
    exact h
  apply le_of_mul_le_mul_left _ hc
  linarith only [sq,mul_le_mul_of_nonneg_left main hn.le]

theorem lower (off : ∀ i j, i ≠ j → A i j ≤ 0)
    (diag : ∀ i, A i i ≤ m) {y : ι → ℝ} (nn : ∀ i, 0 ≤ y i)
    (eq : ∀ i, act A y i = 1) (i : ι) : 1 ≤ m*y i := by
  classical
  calc
    1 = act A y i := (eq i).symm
    _ ≤ ∑ j, if i = j then m*y i else 0 := by
      apply sum_le_sum
      intro j _
      split
      · next e => subst j; exact mul_le_mul_of_nonneg_right (diag i) (nn i)
      · next e => exact mul_nonpos_of_nonpos_of_nonneg (off i j e) (nn j)
    _ = _ := by simp

theorem upper (hn : 0 < n) (hc : 0 < C) (bound : Coercive A n C)
    (small : (Fintype.card ι:ℝ) ≤ 5*n) (off : ∀ i j, i ≠ j → -1 ≤ A i j)
    (diag : ∀ i, n/2 ≤ A i i) {y : ι → ℝ} (nn : ∀ i, 0 ≤ y i)
    (eq : ∀ i, act A y i = 1) (i : ι) : n*y i ≤ 2+10*C := by
  have cost : ∑ j, y j ≤ 5*C := by
    apply le_of_mul_le_mul_left _ hn
    linarith only [budget hn hc bound eq,mul_le_mul_of_nonneg_left small hc.le]
  have gain (j : ι) : 0 ≤ A i j*y j + y j := by
    have h : -1 ≤ A i j := by
      by_cases e : i = j
      · subst j; linarith only [diag i,hn]
      exact off i j e
    linarith only [mul_le_mul_of_nonneg_right h (nn j)]
  have t : A i i*y i + y i ≤ ∑ j, (A i j*y j + y j) :=
    single_le_sum (f := fun j => A i j*y j + y j) (fun j _ => gain j) (mem_univ i)
  rw [sum_add_distrib,← act_def,eq] at t
  linarith only [mul_le_mul_of_nonneg_right (diag i) (nn i),t,nn i,cost]

/-- The normalized response to unit forcing is trapped between two scalar bounds. -/
theorem solve (hn : 0 < n) (hc : 0 < C) (bound : Coercive A n C)
    (small : (Fintype.card ι:ℝ) ≤ 5*n)
    (off : ∀ i j, i ≠ j → -1 ≤ A i j ∧ A i j ≤ 0)
    (diag : ∀ i, n/2 ≤ A i i ∧ A i i ≤ m) :
    ∃ y : ι → ℝ, (∀ i, (∑ j, A i j * y j) = 1) ∧
      ∀ i, 0 < y i ∧ 1 ≤ m * y i ∧ n * y i ≤ 2+10*C := by
  obtain ⟨y,hy⟩ := (bijective hn hc bound).2 (fun _ => 1)
  have eq : ∀ i, act A y i = 1 := fun i => congrFun hy i
  have neg := fun i j h => (off i j h).2
  have nn := maximum_principle hn hc bound neg (y := y) (by intro i; rw [eq]; norm_num)
  refine ⟨y,eq,?_⟩
  intro i
  have l := lower neg (fun j => (diag j).2) nn eq i
  have pos : 0 < y i := by
    apply lt_of_le_of_ne (nn i)
    intro e
    rw [← e,mul_zero] at l
    norm_num at l
  exact ⟨pos,l,upper hn hc bound small (fun i j e => (off i j e).1) (fun j => (diag j).1) nn eq i⟩

/-- The original target, with the quadratic bound stated without division. -/
theorem target (hn : 0 < n) (bound : Coercive A n 500000)
    (small : (Fintype.card ι:ℝ) ≤ 5*n)
    (off : ∀ i j, i ≠ j → -1 ≤ A i j ∧ A i j ≤ 0)
    (diag : ∀ i, n/2 ≤ A i i ∧ A i i ≤ m) :
    ∃ y : ι → ℝ, (∀ i, (∑ j, A i j * y j) = 1) ∧
      ∀ i, 0 < y i ∧ 1 ≤ m * y i ∧ y i ≤ 5000002/n := by
  obtain ⟨y,e,b⟩ := solve hn (by norm_num) bound small off diag
  refine ⟨y,e,?_⟩
  intro i
  exact ⟨(b i).1,(b i).2.1,(le_div_iff₀ hn).mpr (by linarith only [(b i).2.2])⟩

#print axioms budget
#print axioms lower
#print axioms upper
#print axioms solve
#print axioms target
end
end Queens.Inverse168
