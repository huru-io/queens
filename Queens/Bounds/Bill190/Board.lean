import Queens.Bounds.Bill190.Final

namespace Queens.Bill190
open Finset

def Legal {n : ℕ} (C : Finset (Fin n × Fin n)) : Prop :=
  ∀ p ∈ C, ∀ q ∈ C, p ≠ q →
    p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧
    (p.1.val:ℤ) + p.2.val ≠ (q.1.val:ℤ) + q.2.val ∧
    (p.1.val:ℤ) - p.2.val ≠ (q.1.val:ℤ) - q.2.val

/-- A witness in the same coordinate system as the clues. -/
theorem board :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ C : Finset (Fin n × Fin n),
      C.card ≤ (1122664*n)/10000000 → Legal C →
      ∃ B : Finset (Fin n × Fin n), C ⊆ B ∧ B.card = n ∧ Legal B ∧
        (∀ r, ∃! c, (r,c) ∈ B) ∧ (∀ c, ∃! r, (r,c) ∈ B) := by
  obtain ⟨N,h⟩ := permutation
  refine ⟨N,?_⟩
  intro n hn C size safe
  obtain ⟨σ,pin,diag⟩ := h n hn C (by omega) safe
  let B := univ.image (fun r : Fin n => (r,σ r))
  have mem (r c : Fin n) : (r,c) ∈ B ↔ σ r = c := by simp [B]
  refine ⟨B,?_,?_,?_,?_,?_⟩
  · rintro ⟨r,c⟩ hp
    exact (mem r c).mpr (pin _ hp)
  · unfold B
    rw [card_image_of_injective _ (fun i j e => congrArg Prod.fst e)]
    simp
  · rintro ⟨r,c⟩ hr ⟨s,d⟩ hs ne
    obtain rfl := (mem r c).mp hr
    obtain rfl := (mem s d).mp hs
    have rs : r ≠ s := by intro e; subst s; exact ne rfl
    exact ⟨rs,σ.injective.ne rs,diag r s rs⟩
  · intro r
    exact ⟨σ r,(mem r _).mpr rfl,fun c hc => ((mem r c).mp hc).symm⟩
  · intro c
    obtain ⟨r,e⟩ := σ.surjective c
    exact ⟨r,(mem r _).mpr e,fun s hs => σ.injective (((mem s c).mp hs).trans e.symm)⟩

#print axioms board
end Queens.Bill190
