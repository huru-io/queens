import Queens.Bounds.Signal175.Line
import Queens.Bounds.Signal175.Loss
import Queens.Bounds.Arc175.Transfer

namespace Queens.Signal175
open Finset Mask173
noncomputable section
variable {N t : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem four (rough : 1000 < N.minFac) (S : Finset G)
    (dense : 1111*N ≤ 10000*#S) (small : 2*#S ≤ N)
    (r : ℕ → G) (R : Pairs r t) : FirstFour (fun i => nu S (r i)) := by
  obtain ⟨m,l,P,sorted⟩ := orderMask S
  have h := actual rough S dense small l P sorted
  have hm := (Orbit171.enumeration (m:=m) rough l P.nz P.complete P.unique).1
  have hr := (Orbit171.enumeration (m:=t) rough r R.nz R.complete R.unique).1
  obtain ⟨a,b,c,d⟩ := Arc175.caps S l P sorted hm (prefix1 _ h) (prefix2 _ h)
    (prefix3 _ h) (prefix4 _ h) r R hr
  exact ⟨a,b,c,d⟩

theorem cost (rough : 1000 < N.minFac) (S : Finset G)
    (dense : 1111*N ≤ 10000*#S) (small : 2*#S ≤ N)
    (j : ℕ) (r : ℕ → G) (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i=k) :
    s j ≤ ∑ i ∈ range j, min (1-nu S (r i)) (315/1000) := by
  classical
  obtain ⟨m,l,P,sorted⟩ := orderMask S
  have e (i) (hi : i ∈ range j) := P.complete (r i) (nz i hi)
  choose! v hv ev using e
  have inj : Set.InjOn v ↑(range j) := by
    intro i hi k hk eq
    apply uniq i hi k hk
    have ek := ev k hk
    rw [← eq] at ek
    rcases ev i hi with h|h <;> rcases ek with g|g
    · exact Or.inl (h.symm.trans g)
    · exact Or.inr (h.symm.trans g)
    · exact Or.inr (by rw [← g,h,neg_neg])
    · exact Or.inl (neg_inj.mp (h.symm.trans g))
  have jm : j ≤ m := by
    have sub : (range j).image v ⊆ range m := image_subset_iff.mpr hv
    simpa only [card_image_of_injOn inj,card_range] using card_le_card sub
  have pos : 0 < #S := by have := NeZero.pos N; omega
  have mass := (Mask173.ranked (Arc175.unit rough) l P S pos dense
    (fun _ => 0) (fun _ _ => rfl)).1
  refine (clipped _ (actual rough S dense small l P sorted) m mass sorted j jm).trans ?_
  have neg := Arc175.selected l P (fun z => -min (1-nu S z) (315/1000))
    (fun z => by simp only [nu,Mask173.reflect,Complex.norm_conj])
    (fun i k hi hk => neg_le_neg (min_le_min (sub_le_sub_left (sorted i k hi hk) 1) le_rfl))
    r j nz uniq
  rw [sum_neg_distrib,sum_neg_distrib] at neg
  exact neg_le_neg_iff.mp neg

#print axioms four
#print axioms cost
end
end Queens.Signal175
