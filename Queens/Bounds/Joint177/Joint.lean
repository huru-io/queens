import Queens.Bounds.Orbit171.Doubling

namespace Queens.Joint177
open Finset Orbit171
variable {N : ℕ}
local notation "G" => ZMod N

/-- When `N.minFac > 1000`, doubling a list of one to nine nonzero frequencies
sends at least one outside the original pairs up to sign. -/
theorem escape (rough : 1000 < N.minFac) (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 9)
    (r : ℕ → G) (nz : ∀ i ∈ range j, r i ≠ 0) :
    ∃ e ∈ range j, ∀ i ∈ range j, ¬Signed (r i) (2*r e) := by
  by_contra! closed
  have mapped (i : ℕ) : ∃ k : ℕ, i ∈ range j → k ∈ range j ∧ Signed (r k) (2*r i) := by
    by_cases h : i ∈ range j
    · obtain ⟨k,hk,he⟩ := closed i h
      exact ⟨k,fun _ => ⟨hk,he⟩⟩
    · exact ⟨0,fun e => False.elim (h e)⟩
  choose p hp using mapped
  have hzero : 0 ∈ range j := mem_range.mpr lo
  have h := large_closed rough r p (range j) 0 hzero (nz 0 hzero)
    (fun i h => (hp i h).1) (fun i h => (hp i h).2)
  rw [card_range] at h
  omega

/-- Only membership and signed uniqueness are used. The prices need not be even,
nonnegative, or sorted. -/
theorem joint9 (rough : 1000 < N.minFac) (loss : G → ℝ) (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 9) (r : ℕ → G)
    (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) :
    s (j-1)+s (j+1) ≤ ∑ i ∈ range j, (loss (r i)+loss (2*r i)) := by
  obtain ⟨e,he,ext⟩ := escape rough j lo hi r nz
  have lt := mem_range.mp he
  have unit : IsUnit (2:G) := by
    simpa using small_unit rough (d:=2) (by decide) (by decide)
  have dn (i : ℕ) (h : i ∈ range j) : 2*r i ≠ 0 := by
    intro eq
    exact nz i h (unit.mul_right_inj.mp (by rw [eq,mul_zero]))
  let u := fun i : ℕ => if i = j then 2*r e else r i
  have un (i : ℕ) (h : i ∈ range (j+1)) : u i ≠ 0 := by
    have := mem_range.mp h
    by_cases old : i = j
    · simpa [u,old] using dn e he
    · simpa [u,old] using nz i (mem_range.mpr (by omega))
  have uq (i : ℕ) (h : i ∈ range (j+1)) (k : ℕ) (g : k ∈ range (j+1))
      (eq : Signed (u i) (u k)) : i = k := by
    have a := mem_range.mp h
    have b := mem_range.mp g
    by_cases z : i = j <;> by_cases w : k = j <;> simp only [u,z,w,↓reduceIte] at eq
    · omega
    · exact False.elim (ext k (mem_range.mpr (by omega)) eq.symm)
    · exact False.elim (ext i (mem_range.mpr (by omega)) eq)
    · exact uniq i (mem_range.mpr (by omega)) k (mem_range.mpr (by omega)) eq
  have right := cost (j+1) u un uq
  rw [sum_range_succ, sum_congr (s₁:=range j) (s₂:=range j) (g:=fun i => loss (r i))
    rfl (fun i h => by simp [u,(mem_range.mp h).ne])] at right
  have uj : u j = 2*r e := by simp [u]
  rw [uj] at right
  let g := fun i : ℕ => if i=e then j-1 else i
  have gm (i : ℕ) (h : i ∈ range (j-1)) : g i ∈ (range j).erase e := by
    simp only [mem_erase,mem_range,g] at *
    split <;> omega
  have gi (i : ℕ) (h : i ∈ range (j-1)) (k : ℕ) (l : k ∈ range (j-1)) :
      g i = g k → i = k := by
    simp only [mem_range,g] at h l ⊢
    split <;> split <;> omega
  have sum : (∑ i ∈ range (j-1), loss (2*r (g i))) =
      ∑ i ∈ (range j).erase e, loss (2*r i) := by
    refine sum_bij (fun i _ => g i) gm (fun i h k l => gi i h k l) ?_ (fun _ _ => rfl)
    intro b hb
    simp only [mem_erase,mem_range] at hb
    by_cases last : b=j-1
    · refine ⟨e,mem_range.mpr (by omega),?_⟩
      simp [g,last]
    · refine ⟨b,mem_range.mpr (by omega),?_⟩
      simp [g,hb.1]
  have left := cost (j-1) (fun i => 2*r (g i)) (fun i h => dn _ (mem_erase.mp (gm i h)).2)
    (by
      intro i h k l z
      apply gi i h k l
      apply uniq _ (mem_erase.mp (gm i h)).2 _ (mem_erase.mp (gm k l)).2
      rcases z with eq|eq
      · exact Or.inl (unit.mul_right_inj.mp eq)
      · exact Or.inr (unit.mul_right_inj.mp (by rw [mul_neg,eq])))
  rw [sum] at left
  rw [sum_add_distrib,← sum_erase_add _ (fun i => loss (2*r i)) he]
  linarith only [left,right]

/-- The small prefix range used by the fourth-moment payment table. -/
theorem joint (rough : 1000 < N.minFac) (loss : G → ℝ) (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (j : ℕ) (lo : 1 ≤ j) (hi : j ≤ 4) (r : ℕ → G)
    (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) :
    s (j-1)+s (j+1) ≤ ∑ i ∈ range j, (loss (r i)+loss (2*r i)) := by
  exact joint9 rough loss s cost j lo (by omega) r nz uniq

/-- For larger prefixes both lists contribute their own lower bounds. -/
theorem twice (rough : 1000 < N.minFac) (loss : G → ℝ) (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (j : ℕ) (r : ℕ → G)
    (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) :
    2*s j ≤ ∑ i ∈ range j, (loss (r i)+loss (2*r i)) := by
  have unit : IsUnit (2:G) := by
    simpa using small_unit rough (d:=2) (by decide) (by decide)
  have doubled := cost j (fun i => 2*r i)
    (fun i h e => nz i h (unit.mul_right_inj.mp (by rw [e, mul_zero])))
    (by
      intro i h k l z
      apply uniq i h k l
      rcases z with eq|eq
      · exact Or.inl (unit.mul_right_inj.mp eq)
      · exact Or.inr (unit.mul_right_inj.mp (by rw [mul_neg,eq])))
  rw [sum_add_distrib,two_mul]
  exact add_le_add (cost j r nz uniq) doubled

#print axioms escape
#print axioms joint9
#print axioms joint
#print axioms twice
end Queens.Joint177
