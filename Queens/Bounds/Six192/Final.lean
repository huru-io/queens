import Queens.Bounds.Six192.Six
import Queens.Bounds.Connect192.Graph

namespace Queens.Six192
open Finset Mask173 Connect192
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem four_or_five (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) :
    #(active S) = 8 ∨ #(active S) = 10 := by
  obtain ⟨j,l,c,nz,uniq,large,pair⟩ := paired rough S
  have len := size rough S dense small high
  by_contra no
  have q : j = 6 := by omega
  have inj : Set.InjOn l ↑(range j) := fun i hi k hk e => uniq i hi k hk (.inl e)
  have ne : 0 ∉ (range j).image l := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact nz i hi e
  have sep : ∀ a ∈ (range j).image l, -a ∉ (range j).image l := by
    intro a ha h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    obtain rfl := uniq k hk i hi (.inr e)
    exact nz k hk ((Arc175.unit (by omega : 1000 < N.minFac)).mul_right_inj.mp
      (show (2:G)*l k = 2*0 by rw [two_mul,mul_zero]; exact eq_neg_iff_add_eq_zero.mp e))
  have s := six rough S dense ((range j).image l) (by rw [card_image_of_injOn inj,card_range,q])
    ne sep (by simp only [forall_mem_image]; exact fun i hi => (large i hi).le)
  rw [sum_image inj] at s
  linarith only [high,pair,s]

theorem four_two (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) (four : #(active S) = 8) :
    ∃ k ≤ 2, Built (active S) k := by
  obtain ⟨k,_,h,b⟩ := three rough S dense small high
  exact ⟨k,by omega,h⟩

#print axioms four_or_five
#print axioms four_two
end
end Queens.Six192
