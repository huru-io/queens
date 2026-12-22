import Queens.Bounds.Real168.Loads

namespace Queens.Real168
open Finset Torus21 Torus21.Kind Audit168
noncomputable section
variable {n k h N : ℕ} {R : Keep} {y : ↥(labels R) → ℝ}

theorem common_bound (bal : Balanced n k h R) (hm : 0 < (n:ℝ)-k)
    (floor : ∀ j, 1 ≤ ((n:ℝ)-k)*y j) :
    4 ≤ common y row := by
  have ge : (∑ j : ↥(labels R), crossClass row j.val) ≤
      ((n:ℝ)-k) * ∑ j : ↥(labels R), crossClass row j.val * y j := by
    rw [mul_sum]
    apply sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_left (floor j) (crossClass_nn row j.val)
    linarith only [h]
  rw [other_classes bal] at ge
  apply le_of_mul_le_mul_left _ hm
  unfold common
  linarith only [ge,Nat.cast_nonneg (α:=ℝ) h]

def normalized (N : ℕ) (y : ↥(labels R) → ℝ) (p : Point) := raw N y p / common y row

theorem cell_bounds (d : 4 ≤ common y row) {U : ℝ} (pos : 0 ≤ U)
    (price : ∀ j, 0 < y j ∧ y j ≤ U) {p : Point} (hp : p ∈ cells N R) :
    0 ≤ normalized N y p ∧ normalized N y p ≤ U := by
  have dp : 0 < common y row := by linarith
  have ge : 0 ≤ raw N y p :=
    sum_nonneg fun j _ => mul_nonneg (entry_nn _ _ _) (price j).1.le
  have le : raw N y p ≤ (∑ j : ↥(labels R), entry N j.val p) * U := by
    rw [sum_mul]
    exact sum_le_sum fun j _ => mul_le_mul_of_nonneg_left (price j).2 (entry_nn _ _ _)
  rw [four_hits hp] at le
  unfold normalized
  refine ⟨div_nonneg ge dp.le, (div_le_iff₀ dp).mpr (le.trans ?_)⟩
  rw [mul_comm U]
  exact mul_le_mul_of_nonneg_right d pos

theorem scaled_sum (eq : System N y) (a : Kind) {z : ℤ}
    (mem : z ∈ R a) :
    ∑ p ∈ slice N R a z, normalized N y p = common y a / common y row := by
  simp only [normalized,div_eq_mul_inv,← sum_mul,equal_load eq a mem]

theorem row_size (bal : Balanced n k h R) :
    (#(R row) : ℝ) = (n:ℝ) - k := by
  have t := bal.size row
  simp only [Torus21.size] at t
  exact_mod_cast t

theorem axes_one (bal : Balanced n k h R) (hm : 0 < (n:ℝ)-k)
    (d : 4 ≤ common y row) (eq : System N y)
    (a : Kind) (ax : IsAxis a) {z : ℤ} (mem : z ∈ R a) :
    ∑ p ∈ (cells N R).filter (fun p => coord a p = z), normalized N y p = 1 := by
  have u : (#(R a) : ℝ) = (n:ℝ)-k := by
    have t := bal.size a
    rcases ax with rfl|rfl <;> simp only [Torus21.size] at t <;> exact_mod_cast t
  have e := (same_total eq a).trans (same_total eq row).symm
  rw [row_size bal,u] at e
  have h : common y a = common y row := mul_left_cancel₀ hm.ne' e
  have s := scaled_sum eq a mem
  rw [h, div_self (by linarith : common y row ≠ 0)] at s
  rcases ax with rfl|rfl <;> exact s

theorem diagonal_bound (bal : Balanced n k h R) (hm : 0 < (n:ℝ)-k)
    (d : 4 ≤ common y row) (eq : System N y)
    (nn : ∀ p ∈ cells N R, 0 ≤ normalized N y p)
    (σ : ℝ) (slack : σ * ((n:ℝ)-k+h) ≤ h)
    (a : Kind) (diag : a = plus ∨ a = minus) (z : ℤ) :
    ∑ p ∈ (cells N R).filter (fun p => coord a p = z), normalized N y p ≤ 1 - σ := by
  have l : 0 < (n:ℝ)-k+h := by positivity
  have dp : 0 < common y row := by linarith
  have u : (#(R a) : ℝ) = (n:ℝ)-k+h := by
    have t := bal.size a
    rcases diag with rfl|rfl <;> simp only [Torus21.size] at t <;> exact_mod_cast t
  have e := (same_total eq a).trans (same_total eq row).symm
  rw [row_size bal,u] at e
  let w := wrap N a z
  have sub : (cells N R).filter (fun p => coord a p = z) ⊆ slice N R a w := by
    intro p hp
    obtain ⟨m,hz⟩ := mem_filter.mp hp
    exact mem_filter.mpr ⟨m,congrArg (wrap N a) hz⟩
  apply le_trans (sum_le_sum_of_subset_of_nonneg sub fun p hp _ => nn p (mem_filter.mp hp).1)
  by_cases stay : w ∈ R a
  · rw [scaled_sum eq a stay, div_le_iff₀ dp]
    apply le_of_mul_le_mul_left _ l
    linarith only [e,mul_le_mul_of_nonneg_right slack dp.le]
  · have empty : slice N R a w = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨m,hw⟩ := mem_filter.mp hp
      exact stay (hw ▸ kept m a)
    rw [empty,sum_empty]
    apply le_of_mul_le_mul_left _ l
    linarith only [hm,slack]

#print axioms common_bound
#print axioms cell_bounds
#print axioms axes_one
#print axioms diagonal_bound
end
end Queens.Real168
