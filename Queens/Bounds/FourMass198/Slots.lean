import Queens.Bounds.Score198.Transfer
namespace Queens.FourMass198
open Finset Mask173 Double195 Score198 Connect192 Six192
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

set_option maxHeartbeats 3000000 in
theorem ordered (rough : 10000 < N.minFac) (S : Finset G)
    (high : 1388/1000 ≤ excess S) (four : #(active S) = 8) :
    ∃ t u : G, t*u=1 ∧ ∃ a b c d : ℕ, 0<a ∧ a<b ∧ b<c ∧ c<d ∧ 4*d<N ∧
      3422/1000 ≤ signal S u a+signal S u b+signal S u c+signal S u d ∧
      (∀ x : G, x ∈ active S ↔ ∃ i ∈ ({a,b,c,d} : Finset ℕ), x=u*(i:G) ∨ x=-(u*(i:G))) := by
  classical
  obtain ⟨j,l,c,nz,uniq,large,pair⟩ := paired rough S
  have q : j = 4 := by omega
  let A := (range j).image l
  have inj : Set.InjOn l ↑(range j) := fun i hi k hk e => uniq i hi k hk (.inl e)
  have sizeA : #A = 4 := by unfold A; rw [card_image_of_injOn inj,card_range,q]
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
  have total : 3422/1000 ≤ ∑ x ∈ A.image f, nu S x := by
    rw [sum_image fi]
    simp_rw [eq]
    unfold A
    rw [sum_image inj]
    rw [sum_sub_distrib,sum_const,card_range] at pair
    rw [q] at pair ⊢
    norm_num at pair
    linarith only [pair,high]

  have all : A ∪ A.image Neg.neg = active S := by
    have incl : A ⊆ active S := by
      intro y hy
      obtain ⟨i,hi,rfl⟩ := mem_image.mp hy
      exact (Connect192.mem S _).mpr ⟨nz i hi,large i hi⟩
    apply eq_of_subset_of_card_le
    · intro y hy
      rcases mem_union.mp hy with h₁|h₂
      · exact incl h₁
      obtain ⟨x,hx,rfl⟩ := mem_image.mp h₂
      have H := (Connect192.mem S x).mp (incl hx)
      exact (Connect192.mem S _).mpr ⟨neg_ne_zero.mpr H.1,by rw [Connect192.sym];exact H.2⟩
    · have dis : Disjoint A (A.image Neg.neg) := by
        apply disjoint_left.mpr
        intro y hy ha
        obtain ⟨x,hx,rfl⟩ := mem_image.mp ha
        exact sep x hx hy
      rw [card_union_of_disjoint dis,card_image_of_injective A neg_injective,sizeA,four]
  obtain ⟨u,invtu⟩ := inv.exists_right_inv
  have t_inj : Function.Injective (slot t) := fun _ _ e => inv.mul_right_inj.mp (ZMod.val_injective N e)
  let B := (A.image f).image (slot t)
  have len : #B = 4 := by
    unfold B
    rw [card_image_of_injective _ t_inj,card_image_of_injOn fi,sizeA]
  have loc : ∀ i ∈ B, 0 < i ∧ 4*i<N := by
    intro i hi
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨x,hx,rfl⟩ := mem_image.mp hy
    exact low x hx
  have sumB : 3422/1000 ≤ ∑ i ∈ B, signal S u i := by
    unfold B
    rw [sum_image t_inj.injOn]
    simp_rw [pull S t u invtu]
    exact total
  let w := B.orderEmbOfFin len
  let a := w 0
  let b := w 1
  let c := w 2
  let d := w 3
  have ab : a < b := w.strictMono (by decide : (0:Fin 4) < 1)
  have bc : b < c := w.strictMono (by decide : (1:Fin 4) < 2)
  have cd : c < d := w.strictMono (by decide : (2:Fin 4) < 3)
  have ha : a ∈ B := B.orderEmbOfFin_mem len 0
  have hb : b ∈ B := B.orderEmbOfFin_mem len 1
  have hc : c ∈ B := B.orderEmbOfFin_mem len 2
  have hd : d ∈ B := B.orderEmbOfFin_mem len 3
  have BL : B = {a,b,c,d} := by
    ext x
    simp only [mem_insert,mem_singleton]
    refine ⟨fun hx => ?_, by rintro (rfl|rfl|rfl|rfl) <;> assumption⟩
    have sub : x ∈ univ.image w := by rw [show univ.image w = B from B.image_orderEmbOfFin_univ len];exact hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp sub
    fin_cases i <;> simp [a,b,c,d]
  refine ⟨t,u,invtu,a,b,c,d,(loc _ ha).1,ab,bc,cd,(loc _ hd).2,?_,?_⟩
  · rw [BL,sum_insert (by simp;omega),sum_insert (by simp;omega),sum_insert (by simp;omega),
      sum_singleton] at sumB
    linarith only [sumB]
  have back (y : G) : u*(slot t y:G) = y := by
    unfold slot
    rw [ZMod.natCast_zmod_val,← mul_assoc,mul_comm u,invtu,one_mul]
  intro x
  rw [← BL,← all]
  constructor
  · intro hx
    rcases mem_union.mp hx with h₁|h₂
    · refine ⟨slot t (f x),mem_image_of_mem _ (mem_image_of_mem _ h₁),?_⟩
      rw [back]
      unfold f
      split <;> simp
    · obtain ⟨y,hy,rfl⟩ := mem_image.mp h₂
      refine ⟨slot t (f y),mem_image_of_mem _ (mem_image_of_mem _ hy),?_⟩
      rw [back]
      unfold f
      split <;> simp
  · rintro ⟨i,hi,hx⟩
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hi
    obtain ⟨z,hz,rfl⟩ := mem_image.mp hy
    have hz' : -z ∈ A.image Neg.neg := mem_image_of_mem _ hz
    rw [back] at hx
    rw [mem_union]
    unfold f at hx
    split at hx <;> rcases hx with rfl|rfl <;> simp [hz,hz']

#print axioms ordered
end
end Queens.FourMass198
