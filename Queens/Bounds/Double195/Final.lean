import Queens.Bounds.Double195.Grow
import Queens.Bounds.Double195.Lift

namespace Queens.Double195
open Finset Mask173 Connect192 Six192
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

set_option maxHeartbeats 2000000 in
theorem double_active (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S)
    (high : 1388/1000 ≤ excess S) (five : #(active S) = 10) :
    ∃ a ∈ active S, a+a ∈ active S := by
  classical
  obtain ⟨j,l,c,nz,uniq,large,pair⟩ := paired rough S
  have q : j = 5 := by omega
  let A := (range j).image l
  have inj : Set.InjOn l ↑(range j) := fun i hi k hk e => uniq i hi k hk (.inl e)
  have sizeA : #A = 5 := by unfold A; rw [card_image_of_injOn inj,card_range,q]
  have ne : 0 ∉ A := by
    intro h
    obtain ⟨i,hi,e⟩ := mem_image.mp h
    exact nz i hi e
  have sep : ∀ a ∈ A, -a ∉ A := by
    intro a ha h
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨k,hk,e⟩ := mem_image.mp h
    obtain rfl := uniq k hk i hi (.inr e)
    exact nz k hk ((Arc175.unit (by omega : 1000 < N.minFac)).mul_right_inj.mp
      (show (2:G)*l k = 2*0 by rw [two_mul,mul_zero]; exact eq_neg_iff_add_eq_zero.mp e))
  obtain ⟨t,inv,h⟩ := quarter rough A (by omega) ne
  let f : G → G := fun a => if Low t a then a else -a
  have low (a) (ha : a ∈ A) : Low t (f a) := by
    unfold f
    split
    · assumption
    · exact (h a ha).resolve_left (by assumption)
  have eq (a) : nu S (f a) = nu S a := by
    unfold f
    split
    · rfl
    · exact Connect192.sym S a
  have fi : Set.InjOn f ↑A := by
    intro a ha b hb e
    unfold f at e
    split at e <;> split at e
    · exact e
    · exact False.elim (sep b hb (e ▸ ha))
    · exact False.elim (sep a ha (e.symm ▸ hb))
    · exact neg_inj.mp e
  have member : ∀ x ∈ A.image f, x ∈ active S := by
    intro x hx
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hx
    rw [Connect192.mem,eq]
    have ny : y ≠ 0 := fun h => ne (h ▸ hy)
    refine ⟨by unfold f; split <;> simp [ny],?_⟩
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
    exact large i hi
  have total : 4104/1000 ≤ ∑ x ∈ A.image f, nu S x := by
    rw [sum_image fi]
    simp_rw [eq]
    unfold A
    rw [sum_image inj]
    rw [sum_sub_distrib,sum_const,card_range] at pair
    rw [q] at pair ⊢
    norm_num at pair
    linarith only [pair,high]
  obtain ⟨x,hx,d⟩ := Double195.oriented S _ dense ((card_image_of_injOn fi).trans sizeA)
    (fun a ha => ((Connect192.mem S a).mp (member a ha)).2.le) total t inv
    (by simpa only [forall_mem_image] using low)
  exact ⟨x,member x hx,member _ d⟩

theorem two (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) :
    ∃ k ≤ 2, Built (active S) k := by
  rcases four_or_five rough S dense small high with four|five
  · exact four_two rough S dense small high four
  · exact grow_two rough S dense small high five (double_active rough S dense high five)

#print axioms double_active
#print axioms two
end
end Queens.Double195
