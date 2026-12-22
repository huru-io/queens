import Queens.Bounds.Orbit171.Doubling

/-! Derive the permutation and size premises from a complete enumeration of signed pairs. -/
namespace Queens.Orbit171
open Finset

variable {N m : ℕ}
local notation "G" => ZMod N

theorem enumeration (rough : 1000 < N.minFac) (label : ℕ → G)
    (nz : ∀ i ∈ range m, label i ≠ 0)
    (complete : ∀ a : G, a ≠ 0 → ∃ i ∈ range m, Signed (label i) a)
    (unique : ∀ i ∈ range m, ∀ j ∈ range m, Signed (label i) (label j) → i = j) :
    10 ≤ m ∧ ∃ p : ℕ → ℕ, Set.InjOn p ↑(range m) ∧ (range m).image p = range m ∧
      (∀ i ∈ range m, Signed (label (p i)) (2*label i)) ∧ Fourier171.Crossings m p := by
  have u : IsUnit (2 : G) := by
    simpa using small_unit rough (d:=2) (by decide) (by decide)
  have mapped (i : ℕ) : ∃ j : ℕ, i ∈ range m →
      j ∈ range m ∧ Signed (label j) (2*label i) := by
    by_cases hi : i ∈ range m
    · have ne : 2*label i ≠ 0 := by
        intro h
        exact nz _ hi (u.mul_right_inj.mp (by rw [h, mul_zero]))
      obtain ⟨j,hj,e⟩ := complete _ ne
      exact ⟨j, fun _ => ⟨hj,e⟩⟩
    · exact ⟨0,fun h => False.elim (hi h)⟩
  choose p hp using mapped
  have step (i : ℕ) (hi : i ∈ range m) := (hp i hi).2
  have inj : Set.InjOn p ↑(range m) := by
    intro i hi j hj e
    have s := step i hi
    rw [e] at s
    apply unique _ hi _ hj
    rcases s.symm.trans (step j hj) with a|a
    · exact Or.inl (u.mul_right_inj.mp a)
    · exact Or.inr (u.mul_right_inj.mp (by rw [mul_neg, a]))
  have onto : (range m).image p = range m := by
    apply eq_of_subset_of_card_le _ (card_image_of_injOn inj).ge
    intro j hj
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hj
    exact (hp _ hi).1
  have : Nontrivial G := ZMod.nontrivial_iff.mpr (by
    intro e
    rw [e,Nat.minFac_one] at rough
    omega)
  obtain ⟨i,hi,_⟩ := complete 1 one_ne_zero
  have hm := large_closed rough label p (range m) i hi (nz _ hi)
    (fun j hj => (hp j hj).1) step
  rw [card_range] at hm
  exact ⟨hm, p, inj, onto, step, crossings rough label p hm nz inj onto step⟩

#print axioms enumeration
end Queens.Orbit171
