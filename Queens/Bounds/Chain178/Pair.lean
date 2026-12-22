import Queens.Bounds.Joint177.Paired

namespace Queens.Chain178
open Finset Orbit171
variable {N : ℕ}
local notation "G" => ZMod N

/-- Two distinct doubling edges either form a three-term chain up to sign
or touch four signed pairs. -/
theorem pair (rough : 1000 < N.minFac) (loss : G → ℝ) (sym : ∀ a, loss (-a)=loss a)
    (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (b : ℝ) (le : b ≤ s 4)
    (chain : ∀ a : G, a ≠ 0 → b ≤ loss a + 2*loss (2*a) + loss (2*(2*a)))
    (r : ℕ → G) (nz : ∀ i ∈ range 2, r i ≠ 0)
    (uniq : ∀ i ∈ range 2, ∀ k ∈ range 2, r i = r k ∨ r i = -r k → i = k) :
    b ≤ ∑ i ∈ range 2, (loss (r i)+loss (2*r i)) := by
  by_cases cross : ∃ i ∈ range 2, ∃ j ∈ range 2, Signed (r i) (2*r j)
  · obtain ⟨i,hi,j,hj,h⟩ := cross
    have ne : i ≠ j := by
      rintro rfl
      have t := separate rough (nz i hi) (i:=0) (j:=1) (by decide) (by decide)
      exact t (by simpa only [pow_one,pow_zero,one_mul] using h.symm)
    have a : loss (r i) + loss (2*r i) = loss (2*r j) + loss (2*(2*r j)) := by
      rcases h with e|e
      · rw [e]
      · rw [e,mul_neg,sym,sym]
    have e : (∑ k ∈ range 2, (loss (r k)+loss (2*r k))) =
        (loss (r j)+loss (2*r j)) + (loss (r i)+loss (2*r i)) := by
      simp only [sum_range_succ,sum_range_zero,zero_add]
      simp only [mem_range] at hi hj
      rcases (show (j=0 ∧ i=1) ∨ (j=1 ∧ i=0) by omega) with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
      · rfl
      · rw [add_comm]
    rw [e,a]
    refine (chain (r j) (nz j hj)).trans_eq ?_
    rw [two_mul]
    ac_rfl
  · push Not at cross
    have u : IsUnit (2:G) := by
      simpa using small_unit rough (d:=2) (by decide) (by decide)
    let v (i : ℕ) := if i < 2 then r i else 2*r (i-2)
    have vn (i : ℕ) (hi : i ∈ range 4) : v i ≠ 0 := by
      have := mem_range.mp hi
      unfold v
      split
      · exact nz i (mem_range.mpr (by omega))
      · intro eq
        exact nz (i-2) (mem_range.mpr (by omega)) (u.mul_right_inj.mp (by rw [eq,mul_zero]))
    have vu (i : ℕ) (hi : i ∈ range 4) (j : ℕ) (hj : j ∈ range 4)
        (h : Signed (v i) (v j)) : i = j := by
      simp only [mem_range] at hi hj
      unfold v at h
      split at h <;> split at h
      · exact uniq i (mem_range.mpr (by omega)) j (mem_range.mpr (by omega)) h
      · exact False.elim (cross i (mem_range.mpr (by omega)) (j-2) (mem_range.mpr (by omega)) h)
      · exact False.elim (cross j (mem_range.mpr (by omega)) (i-2) (mem_range.mpr (by omega)) h.symm)
      · have e : i-2 = j-2 := by
          apply uniq (i-2) (mem_range.mpr (by omega)) (j-2) (mem_range.mpr (by omega))
          rcases h with h|h
          · exact Or.inl (u.mul_right_inj.mp h)
          · exact Or.inr (u.mul_right_inj.mp (by rw [h,mul_neg]))
        omega
    refine (le.trans (cost 4 v vn vu)).trans_eq ?_
    norm_num [sum_range_succ,v]
    ac_rfl

#print axioms pair
end Queens.Chain178
