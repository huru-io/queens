import Queens.Bounds.Joint177.Joint

namespace Queens.Joint177
open Finset
variable {N : ℕ}
local notation "G" => ZMod N

noncomputable def bill (s : ℕ → ℝ) (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ 4 then s (j-1)+s (j+1) else 2*s j

theorem paid (rough : 1000 < N.minFac) (loss : G → ℝ) (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (j : ℕ) (r : ℕ → G)
    (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) :
    bill s j ≤ ∑ i ∈ range j, (loss (r i)+loss (2*r i)) := by
  unfold bill
  split
  · subst j
    simp
  split
  · exact joint rough loss s cost j (by omega) (by omega) r nz uniq
  · exact twice rough loss s cost j r nz uniq

theorem paidHalf (rough : 1000 < N.minFac) (loss : G → ℝ) (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (j : ℕ) (r : ℕ → G)
    (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k)
    (h : G) (inv : 2*h=1) :
    bill s j ≤ ∑ i ∈ range j, (loss (r i)+loss (h*r i)) := by
  have mul (x : G) : 2 * (h*x) = x := by rw [← mul_assoc,inv,one_mul]
  have hn (i : ℕ) (hi : i ∈ range j) : h*r i ≠ 0 := by
    intro e
    exact nz i hi (by rw [← mul (r i),e,mul_zero])
  have hu (i : ℕ) (hi : i ∈ range j) (k : ℕ) (hk : k ∈ range j)
      (eq : h*r i = h*r k ∨ h*r i = -(h*r k)) : i = k := by
    apply uniq i hi k hk
    rcases eq with a|a
    · left
      rw [← mul (r i),a,mul]
    · right
      rw [← mul (r i),a,mul_neg,mul]
  refine (paid rough loss s cost j (fun i => h*r i) hn hu).trans ?_
  apply sum_le_sum
  intro i _
  rw [mul,add_comm]

#print axioms paid
#print axioms paidHalf
end Queens.Joint177
