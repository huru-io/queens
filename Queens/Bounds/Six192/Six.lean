import Queens.Bounds.Six192.Quarter
import Queens.Bounds.Six192.Charge

namespace Queens.Six192
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem pairBudget (S : Finset G) (dense : 560684*N ≤ 5000001*#S) (t M : G)
    (small : Low t M) (B : Finset G) (f : G → G) (inj : Function.Injective f)
    (lo : ∀ a ∈ B, 0 < (t*f a).val ∧ (t*f a).val < (t*M).val)
    (mid : ∀ a ∈ B, 0 < (t*a).val ∧ (t*a).val < (t*M).val) :
    (nu S M)^2 + (∑ a ∈ B, (nu S (f a))^2) +
        (∑ a ∈ B, (nu S (M+a))^2) ≤ 7917681/2000000 := by
  unfold Low at small
  have hi (a) (ha : a ∈ B) : (t*M).val < (t*(M+a)).val ∧ 2*(t*(M+a)).val < N := by
    obtain ⟨u,v⟩ := mid a ha
    rw [mul_add,ZMod.val_add_of_lt (by omega)]
    omega
  let D := B.image (fun a => M+a)
  have sep : Disjoint (insert M (B.image f)) D := by
    rw [disjoint_left]
    intro x hx h
    obtain ⟨a,ma,rfl⟩ := mem_image.mp h
    have p := (hi a ma).1
    rcases mem_insert.mp hx with h|h
    · exact p.ne (congrArg (fun y : G => (t*y).val) h.symm)
    obtain ⟨b,mb,e⟩ := mem_image.mp h
    have q := (lo b mb).2
    rw [e] at q
    omega
  have nm : M ∉ B.image f := by
    intro h
    obtain ⟨b,mb,e⟩ := mem_image.mp h
    have q := (lo b mb).2
    rw [e] at q
    omega
  have h := budget S dense t (insert M (B.image f) ∪ D) (by
    intro x hx
    unfold Half
    rcases mem_union.mp hx with a|a
    · rcases mem_insert.mp a with rfl|a
      · omega
      obtain ⟨y,hy,rfl⟩ := mem_image.mp a
      have := lo y hy
      omega
    obtain ⟨y,hy,rfl⟩ := mem_image.mp a
    have := hi y hy
    omega)
  rw [sum_union sep,sum_insert nm,sum_image inj.injOn] at h
  unfold D at h
  rw [sum_image (fun _ _ _ _ eq => add_left_cancel eq)] at h
  exact h

theorem oriented (S : Finset G) (dense : 560684*N ≤ 5000001*#S) (t : G) (inv : IsUnit t)
    (A : Finset G) (size : #A = 6) (small : ∀ a ∈ A, Low t a)
    (active : ∀ a ∈ A, 682/1000 ≤ nu S a) :
    ∑ a ∈ A, nu S a < 4786/1000 := by
  obtain ⟨M,hM,top⟩ := exists_max_image A (fun a => (t*a).val) (card_pos.mp (by omega))
  let B := A.erase M
  have mid (a : G) (ha : a ∈ B) : 0 < (t*a).val ∧ (t*a).val < (t*M).val := by
    obtain ⟨ne,ma⟩ := mem_erase.mp ha
    refine ⟨(small _ ma).1, lt_of_le_of_ne (top a ma) ?_⟩
    exact fun h => ne (inv.mul_right_inj.mp (ZMod.val_injective N h))
  have lo (a : G) (ha : a ∈ B) : 0 < (t*(M-a)).val ∧ (t*(M-a)).val < (t*M).val := by
    obtain ⟨u,v⟩ := mid a ha
    rw [mul_sub,ZMod.val_sub v.le]
    omega
  by_contra! big
  rw [← add_sum_erase A _ hM] at big
  exact charge S dense M B (by simp [B,card_erase_of_mem hM,size]) (active M hM) big
    (pairBudget S dense t M (small M hM) B id Function.injective_id mid mid)
    (pairBudget S dense t M (small M hM) B (fun a => M-a)
      (fun _ _ h => sub_right_injective h) lo mid)

theorem six (rough : 10000 < N.minFac) (S : Finset G) (dense : 560684*N ≤ 5000001*#S)
    (A : Finset G) (size : #A = 6) (nz : 0 ∉ A) (uniq : ∀ a ∈ A, -a ∉ A)
    (active : ∀ a ∈ A, 682/1000 ≤ nu S a) :
    ∑ a ∈ A, (nu S a - 682/1000) < 694/1000 := by
  classical
  obtain ⟨t,inv,h⟩ := quarter rough A size.le nz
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
    · simp only [nu,Mask173.reflect,Complex.norm_conj]
  have inj : Set.InjOn f ↑A := by
    intro a ha b hb e
    unfold f at e
    split at e <;> split at e
    · exact e
    · exact False.elim (uniq b hb (e ▸ ha))
    · exact False.elim (uniq a ha (e.symm ▸ hb))
    · exact neg_inj.mp e
  have r := oriented S dense t inv (A.image f) ((card_image_of_injOn inj).trans size)
    (by simpa only [forall_mem_image] using low)
    (by simp only [forall_mem_image,eq]; exact active)
  rw [sum_image inj] at r
  simp_rw [eq] at r
  rw [sum_sub_distrib,sum_const,size]
  norm_num
  linarith

#print axioms pairBudget
#print axioms oriented
#print axioms six
end
end Queens.Six192
