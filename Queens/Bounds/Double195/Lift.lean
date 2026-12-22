import Queens.Bounds.Double195.Order
import Queens.Bounds.Outside195.Pairs

namespace Queens.Double195
open Finset Mask173 Six192 Outside195
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def slot (t x : G) := (t*x).val

theorem additions (t a b : G) (x : Low t a) (y : Low t b)
    (ord : slot t b < slot t a) :
    slot t (a+b) = slot t a + slot t b ∧ slot t (a-b) = slot t a - slot t b ∧
    Half t (a+b) ∧ Half t (a-b) := by
  unfold slot at *
  unfold Low at *
  unfold Half
  rw [mul_add,mul_sub,ZMod.val_add_of_lt (by omega),ZMod.val_sub ord.le]
  omega

theorem lock (S A : Finset G) (dense : 560684*N ≤ 5000001*#S) (size : #A = 5)
    (floor : ∀ x ∈ A, 682/1000 ≤ nu S x)
    (total : 4104/1000 ≤ ∑ x ∈ A, nu S x)
    (t : G) (low : ∀ a ∈ A, Low t a) : Locked (A.image (slot t)) := by
  intro p hp q hq r hr s hs lt lt'
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hp
  obtain ⟨b,hb,rfl⟩ := mem_image.mp hq
  obtain ⟨c,hc,rfl⟩ := mem_image.mp hr
  obtain ⟨d,hd,rfl⟩ := mem_image.mp hs
  obtain ⟨i,j,ab,ab'⟩ := additions t a b (low a ha) (low b hb) lt
  obtain ⟨k,l,cd,cd'⟩ := additions t c d (low c hc) (low d hd) lt'
  rw [← i,← j,← k,← l]
  unfold Hit
  by_contra! ne
  obtain ⟨u,v,w,z,e,f,g,h,m,n⟩ := ne
  apply exclude S A dense size floor total a b c d ha hb hc hd
  · exact card_eq_four.mpr ⟨_,_,_,_,mt (congrArg (slot t)) e,mt (congrArg (slot t)) f,
      mt (congrArg (slot t)) g,mt (congrArg (slot t)) h,mt (congrArg (slot t)) m,
      mt (congrArg (slot t)) n,rfl⟩
  · apply disjoint_left.mpr
    intro x hx hx'
    have key := mem_image_of_mem (slot t) hx
    simp only [out,mem_insert,mem_singleton] at hx'
    rcases hx' with rfl|rfl|rfl|rfl
    · exact u key
    · exact v key
    · exact w key
    · exact z key
  · have half (x) (hx : x ∈ A ∪ out a b c d) : Half t x := by
      simp only [mem_union,out,mem_insert,mem_singleton] at hx
      rcases hx with hx|rfl|rfl|rfl|rfl
      · obtain ⟨p,q⟩ := low x hx
        exact ⟨p,by omega⟩
      · exact ab
      · exact ab'
      · exact cd
      · exact cd'
    intro x hx neg
    obtain ⟨o,p⟩ := half x hx
    obtain ⟨q,r⟩ := half (-x) neg
    have sum := ZMod.val_add_of_lt (a:=t*x) (b:=t*(-x)) (by omega)
    rw [mul_neg,add_neg_cancel,ZMod.val_zero] at sum
    omega

theorem oriented (S A : Finset G) (dense : 560684*N ≤ 5000001*#S) (size : #A = 5)
    (floor : ∀ x ∈ A, 682/1000 ≤ nu S x)
    (total : 4104/1000 ≤ ∑ x ∈ A, nu S x)
    (t : G) (unit : IsUnit t) (low : ∀ a ∈ A, Low t a) : ∃ x ∈ A, x+x ∈ A := by
  have inj : Function.Injective (slot t) := fun _ _ h => unit.mul_right_inj.mp (ZMod.val_injective N h)
  obtain ⟨x,hx,h⟩ := forced _ ((card_image_of_injective A inj).trans size)
    (by rintro _ hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact (low a ha).1)
    (lock S A dense size floor total t low)
  obtain ⟨a,ha,rfl⟩ := mem_image.mp hx
  have val : slot t (a+a) = slot t a + slot t a := by
    obtain ⟨_,q⟩ := low a ha
    unfold slot
    rw [mul_add,ZMod.val_add_of_lt (by omega)]
  rw [← val] at h
  obtain ⟨b,hb,e⟩ := mem_image.mp h
  exact ⟨a,ha,inj e ▸ hb⟩

#print axioms lock
#print axioms oriented
end
end Queens.Double195
