import Queens.Bounds.Score198.Core
import Queens.Bounds.Double195.Final
namespace Queens.Score198
open Finset Mask173 Double195 Connect192 Six192
noncomputable section

def Ray (N : ℕ) (f : ℕ → ℝ) : Prop := ∀ i, 0 < i → i < N →
  f i + f (2*i) + f (3*i) + f (4*i) + f (5*i) < 4104/1000

def Local (N : ℕ) : Prop := ∀ (f : ℕ → ℝ) (A : Finset ℕ), Profile N f →
  Ray N f → #A = 5 → (∀ i ∈ A, 0 < i ∧ 4*i < N) → Locked A →
  4104/1000 ≤ ∑ i ∈ A, f i → False

variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def Harmonic (S : Finset G) : Prop := ∀ g : G, g ≠ 0 →
  nu S g + nu S (2*g) + nu S (3*g) + nu S (4*g) + nu S (5*g) < 4104/1000

theorem ray (S : Finset G) (t u : G) (inv : t*u = 1) (h : Harmonic S) :
    Ray N (signal S u) := by
  intro i pos small
  have nz : u*(i:G) ≠ 0 := by
    intro e
    have z := congrArg (fun a : G => t*a) e
    change t*(u*(i:G)) = t*0 at z
    rw [← mul_assoc,inv,one_mul,mul_zero] at z
    have q := congrArg ZMod.val z
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt small,ZMod.val_zero] at q
    omega
  specialize h _ nz
  unfold signal
  push_cast
  convert h using 2 <;> ring_nf

theorem pull (S : Finset G) (t u : G) (inv : t*u = 1) (a : G) :
    signal S u (slot t a) = nu S a := by
  unfold signal slot
  rw [ZMod.natCast_zmod_val,← mul_assoc,mul_comm u,inv,one_mul]

theorem transfer (S A : Finset G) (dense : 560684*N ≤ 5000001*#S) (size : #A = 5)
    (floor : ∀ x ∈ A, 682/1000 ≤ nu S x)
    (total : 4104/1000 ≤ ∑ x ∈ A, nu S x)
    (t : G) (unit : IsUnit t) (low : ∀ a ∈ A, Low t a)
    (arith : Local N) (harm : Harmonic S) : False := by
  obtain ⟨u,inv⟩ := unit.exists_right_inv
  have inj : Function.Injective (slot t) := fun _ _ h => unit.mul_right_inj.mp (ZMod.val_injective N h)
  refine arith (signal S u) (A.image (slot t)) (profile S dense t u inv) (ray S t u inv harm)
    ((card_image_of_injective A inj).trans size) ?_ (lock S A dense size floor total t low) ?_
  · intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; exact low a ha
  · rw [sum_image inj.injOn]
    simp_rw [pull S t u inv]
    exact total
set_option maxHeartbeats 2000000 in
theorem impossible (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S)
    (high : 1388/1000 ≤ excess S) (five : #(active S) = 10) :
    Local N → Harmonic S → False := by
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
  have total : 4104/1000 ≤ ∑ x ∈ A.image f, nu S x := by
    rw [sum_image fi]
    simp_rw [eq]
    unfold A
    rw [sum_image inj]
    rw [sum_sub_distrib,sum_const,card_range] at pair
    rw [q] at pair ⊢
    norm_num at pair
    linarith only [pair,high]

  exact transfer S _ dense ((card_image_of_injOn fi).trans sizeA)
    (by intro x hx; obtain ⟨a,ha,rfl⟩ := mem_image.mp hx; rw [eq]; obtain ⟨i,hi,rfl⟩ := mem_image.mp ha; exact (large i hi).le)
    total t inv (by simpa only [forall_mem_image] using low)

#print axioms ray
#print axioms transfer
#print axioms impossible
end
end Queens.Score198
