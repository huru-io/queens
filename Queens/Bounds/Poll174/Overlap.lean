import Queens.Bounds.Endpoint168.Link
import Mathlib.Combinatorics.Additive.ETransform

namespace Queens.Poll174
open Finset

variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Additive stabilizer of a set, as in Shift169.Growth. -/
private def periods (A : Finset G) : AddSubgroup G where
  carrier := {d | ∀ x, x ∈ A ↔ x+d ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc]
    exact (ha x).trans (hb _)
  neg_mem' := by
    intro a ha x
    simpa using (ha (x + -a)).symm

/-- If A is nonempty and proper and B is larger than the largest proper subgroup,
some translate of B has points both inside and outside A. -/
theorem overlap (A B : Finset (ZMod N)) (ha : A.Nonempty) (small : A.card < N)
    (large : N / N.minFac < B.card) :
    ∃ e : ZMod N, (A ∩ B.image (fun b => b+e)).Nonempty ∧
      (A ∩ B.image (fun b => b+e)).card < B.card := by
  by_contra! bad
  have hb : B.Nonempty := card_pos.mp (lt_of_le_of_lt (Nat.zero_le _) large)
  have shift (x : G) (hx : x ∈ A) (a b : G) (h : a ∈ B) (h' : b ∈ B) :
      x+(a-b) ∈ A := by
    let e := x-b
    let U := B.image (fun v => v+e)
    have m : x ∈ A ∩ U :=
      mem_inter.mpr ⟨hx,mem_image.mpr ⟨b,h',by unfold e; abel⟩⟩
    have q : U.card ≤ (A ∩ U).card := le_trans card_image_le (bad e ⟨x,m⟩)
    have eq : A ∩ U = U := eq_of_subset_of_card_le inter_subset_right q
    have aa : a+e ∈ A ∩ U := by rw [eq]; exact mem_image.mpr ⟨a,h,rfl⟩
    rw [show x+(a-b) = a+e by unfold e; abel]
    exact (mem_inter.mp aa).1
  obtain ⟨b,hb'⟩ := hb
  have diff (a : G) (ha' : a ∈ B) : a-b ∈ periods A := by
    intro x
    refine ⟨fun h => shift x h a b ha' hb',fun h => ?_⟩
    rw [show x = x+(a-b)+(b-a) by abel]
    exact shift _ h b a hb' ha'
  let f : ↥B → ↥(periods A) := fun a => ⟨a.val-b,diff _ a.property⟩
  have inj : Function.Injective f := by
    intro x y h
    have e : x.val-b = y.val-b := congrArg Subtype.val h
    exact Subtype.ext (sub_left_inj.mp e)
  have size := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α:=↥B),Fintype.card_coe] at size
  have eq := (periods A).index_mul_card
  rw [Nat.card_eq_fintype_card (α := G),ZMod.card] at eq
  have top : periods A = ⊤ := by
    apply AddSubgroup.index_eq_one.mp
    by_contra ne
    have nz : (periods A).index ≠ 0 := by intro h; rw [h,zero_mul] at eq; omega
    have hi := Nat.minFac_le_of_dvd (show 2 ≤ (periods A).index by omega)
      (show (periods A).index ∣ N from ⟨_,eq.symm⟩)
    apply (not_le.mpr large)
    apply (Nat.le_div_iff_mul_le (Nat.minFac_pos N)).mpr
    rw [Nat.mul_comm]
    exact (Nat.mul_le_mul hi size).trans eq.le
  obtain ⟨x,hx⟩ := ha
  have full : A = univ := by
    apply eq_univ_of_forall
    intro u
    have mem : u-x ∈ periods A := by rw [top]; trivial
    simpa using (mem x).mp hx
  rw [full,card_univ,ZMod.card] at small
  exact (lt_irrefl _ small)

#print axioms overlap
end Queens.Poll174
