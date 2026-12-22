import Queens.Bounds.Endpoint168.Link
import Mathlib.Combinatorics.Additive.ETransform

namespace Queens.Shift169
open Finset
open scoped Pointwise

variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def periods (A : Finset G) : AddSubgroup G where
  carrier := {d | ∀ x, x ∈ A ↔ x+d ∈ A}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb x
    rw [← add_assoc]
    exact (ha x).trans (hb _)
  neg_mem' := by
    intro a ha x
    simpa using (ha (x + -a)).symm

theorem spread (rough : 1000 < N.minFac) (A B : Finset G) (ha : A.Nonempty)
    (large : N < 1000 * B.card) (proper : (A+B).card < N) :
    ∃ e : G, (addDysonETransform e (A,B)).2.Nonempty ∧
      (addDysonETransform e (A,B)).2.card < B.card := by
  by_contra! bad
  have hn := NeZero.pos N
  have hb : B.Nonempty := card_pos.mp (by omega)
  have shift (x : G) (hx : x ∈ A) (a b : G) (h : a ∈ B) (h' : b ∈ B) :
      x+(a-b) ∈ A := by
    let e := x-b
    have sub : (addDysonETransform e (A,B)).2 ⊆ B := inter_subset_left
    have mem : b ∈ (addDysonETransform e (A,B)).2 :=
      mem_inter.mpr ⟨h',mem_vadd_finset.mpr ⟨x,hx,by change -e+x=b;unfold e;abel⟩⟩
    have eq := eq_of_subset_of_card_le sub (bad e ⟨b,mem⟩)
    have aa : a ∈ (addDysonETransform e (A,B)).2 := eq.symm ▸ h
    obtain ⟨u,hu,he⟩ := mem_vadd_finset.mp (mem_inter.mp aa).2
    change -e+u=a at he
    rw [show x+(a-b) = u by rw [← he]; unfold e; abel]
    exact hu
  obtain ⟨b,hb'⟩ := hb
  have diff (a : G) (ha' : a ∈ B) : a-b ∈ periods A := by
    intro x
    refine ⟨fun h => shift x h a b ha' hb',fun h => ?_⟩
    simpa [← add_assoc] using (show x ∈ A from by
      rw [show x = x+(a-b)+(b-a) by abel]
      exact shift _ h b a hb' ha')
  let f : ↥B → ↥(periods A) := fun a => ⟨a.val-b,diff _ a.property⟩
  have inj : Function.Injective f := by
    intro x y h
    have e : x.val-b = y.val-b := congrArg Subtype.val h
    exact Subtype.ext (sub_left_inj.mp e)
  have size := Nat.card_le_card_of_injective f inj
  rw [Nat.card_eq_fintype_card (α:=↥B),Fintype.card_coe] at size
  have eq := (periods A).index_mul_card
  rw [Nat.card_eq_fintype_card (α := G),ZMod.card] at eq
  have pos : 0 < Nat.card ↥(periods A) := by omega
  have hi : (periods A).index ≤ 1000 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [eq]
    omega
  have top : periods A = ⊤ := by
    apply AddSubgroup.index_eq_one.mp
    by_contra ne
    have nz : (periods A).index ≠ 0 := by intro h; rw [h,zero_mul] at eq;omega
    have := Nat.minFac_le_of_dvd (show 2 ≤ (periods A).index by omega)
      (show (periods A).index ∣ N from ⟨_,eq.symm⟩)
    omega
  obtain ⟨x,hx⟩ := ha
  have full : A = univ := by
    apply eq_univ_of_forall
    intro u
    have mem : u-x ∈ periods A := by rw [top]; trivial
    simpa using (mem x).mp hx
  have := card_le_card_add_right (s:=A) (show B.Nonempty from ⟨b,hb'⟩)
  rw [full,card_univ,ZMod.card] at this
  rw [full] at proper
  omega

/-- Growth with the largest possible proper subgroup as the error term. -/
theorem growth (rough : 1000 < N.minFac) (A B : Finset G) (ha : A.Nonempty)
    (hb : B.Nonempty) (proper : (A+B).card < N) :
    1000*(A.card+B.card) ≤ 1000*(A+B).card + N := by
  by_cases small : 1000 * B.card ≤ N
  · have := card_le_card_add_right (s:=A) hb
    omega
  obtain ⟨e,h,lt⟩ := spread rough A B ha (by omega) proper
  have sub := card_le_card (addDysonETransform.subset e (A,B))
  have eq := addDysonETransform.card e (A,B)
  have ih := growth rough (addDysonETransform e (A,B)).1 (addDysonETransform e (A,B)).2
    (ha.mono subset_union_left) h (lt_of_le_of_lt sub proper)
  change 1000*(A.card+B.card) ≤ 1000*(A+B).card + N
  rw [eq] at ih
  exact le_trans ih (Nat.add_le_add_right (Nat.mul_le_mul_left 1000 sub) _)
termination_by B.card
decreasing_by exact lt

#print axioms growth
end Queens.Shift169
