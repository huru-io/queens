import Queens.Bounds.Torus21
import Mathlib.Data.Int.ModEq
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Finset.Card
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace Queens.Audit168
open Torus21 Torus21.Kind Finset

abbrev Point := ℤ × ℤ
def axis (N : ℕ) := (indices N).toFinset
def grid (N : ℕ) := axis N ×ˢ axis N
def atLine (N : ℕ) (a : Kind) (p : Point) := wrap N a (coord a p)
def line (N : ℕ) (a : Kind) (z : ℤ) := (grid N).filter fun p => atLine N a p = z

variable {N n : ℕ} {p q : Point} {a b : Kind} {z w : ℤ}

@[simp] theorem mem_axis : z ∈ axis N ↔ 0 ≤ z ∧ z < N := by simp [axis]
@[simp] theorem card_axis (N : ℕ) : #(axis N) = N := by
  have h : (indices N).Nodup := by
    unfold indices
    exact List.Nodup.map (fun i j h => Int.ofNat.inj h) List.nodup_range
  rw [axis, List.toFinset_card_of_nodup h]
  simp [indices]

theorem wrap_mem (hn : 0 < N) (x : ℤ) : x % (N : ℤ) ∈ axis N :=
  mem_axis.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩

theorem inside (hp : p ∈ grid N) (a : Kind) : atLine N a p ∈ axis N := by
  obtain ⟨hx,hy⟩ := mem_product.mp hp
  have hn : 0 < N := by have := mem_axis.mp hx; omega
  cases a
  · exact hx
  · exact hy
  · exact wrap_mem hn _
  · exact wrap_mem hn _

theorem axis_congr (hz : z ∈ axis N) (hw : w ∈ axis N) (hc : z ≡ w [ZMOD (N : ℤ)]) : z = w := by
  obtain ⟨l,r⟩ := mem_axis.mp hz
  obtain ⟨l',r'⟩ := mem_axis.mp hw
  change z % (N : ℤ) = w % (N : ℤ) at hc
  rwa [Int.emod_eq_of_lt l r, Int.emod_eq_of_lt l' r'] at hc

/-- Only the two different diagonal families require odd modulus. -/
theorem separate (odd : Odd (N : ℤ)) (hp : p ∈ grid N) (hq : q ∈ grid N) (ne : a ≠ b)
    (ha : atLine N a p = atLine N a q) (hb : atLine N b p = atLine N b q) : p = q := by
  obtain ⟨px,py⟩ := mem_product.mp hp
  obtain ⟨qx,qy⟩ := mem_product.mp hq
  have X := axis_congr px qx
  have Y := axis_congr py qy
  have rp (r : p.1 = q.1) (d : p.1+p.2 ≡ q.1+q.2 [ZMOD (N : ℤ)]) : p = q := by
    rw [r] at d
    exact Prod.ext r (Y (d.add_left_cancel' _))
  have rm (r : p.1 = q.1) (d : p.1-p.2 ≡ q.1-q.2 [ZMOD (N : ℤ)]) : p = q := by
    rw [r] at d
    have v := d.sub_left q.1
    simp only [sub_sub_cancel] at v
    exact Prod.ext r (Y v)
  have cp (c : p.2 = q.2) (d : p.1+p.2 ≡ q.1+q.2 [ZMOD (N : ℤ)]) : p = q := by
    rw [c] at d
    exact Prod.ext (X (d.add_right_cancel' _)) c
  have cm (c : p.2 = q.2) (d : p.1-p.2 ≡ q.1-q.2 [ZMOD (N : ℤ)]) : p = q := by
    rw [c] at d
    have v := d.add_right q.2
    simp only [sub_add_cancel] at v
    exact Prod.ext (X v) c
  have pm (s : p.1+p.2 ≡ q.1+q.2 [ZMOD (N : ℤ)])
      (d : p.1-p.2 ≡ q.1-q.2 [ZMOD (N : ℤ)]) : p = q := by
    obtain ⟨t,ht⟩ := odd
    have v := (s.add d).mul_left (-t)
    have eq (x y : ℤ) : -t * (x + y + (x-y)) = x + (N:ℤ)*(-x) := by rw [ht]; ring
    rw [eq,eq,Int.add_modulus_mul_modEq_iff,Int.modEq_add_modulus_mul_iff] at v
    exact rp (X v) s
  cases a <;> cases b <;> first
    | exact (ne rfl).elim
    | exact Prod.ext ha hb
    | exact Prod.ext hb ha
    | exact rp ha hb
    | exact rp hb ha
    | exact rm ha hb
    | exact rm hb ha
    | exact cp ha hb
    | exact cp hb ha
    | exact cm ha hb
    | exact cm hb ha
    | exact pm ha hb
    | exact pm hb ha

/-- A complete torus line contains at least N cells, before deleting any labels. -/
theorem full (hz : z ∈ axis N) (a : Kind) : N ≤ #(line N a z) := by
  have hn : 0 < N := by have := mem_axis.mp hz; omega
  conv_lhs => rw [← card_axis N]
  cases a
  · exact card_le_card_of_injOn (fun y => (z,y))
      (fun _ hy => mem_filter.mpr ⟨mem_product.mpr ⟨hz,hy⟩,rfl⟩)
      (fun _ _ _ _ e => congrArg Prod.snd e)
  · exact card_le_card_of_injOn (fun x => (x,z))
      (fun _ hx => mem_filter.mpr ⟨mem_product.mpr ⟨hx,hz⟩,rfl⟩)
      (fun _ _ _ _ e => congrArg Prod.fst e)
  · refine card_le_card_of_injOn (fun x => (x,(z-x) % (N:ℤ))) ?_
      (fun _ _ _ _ e => congrArg Prod.fst e)
    intro x hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,wrap_mem hn _⟩,?_⟩
    change (x + (z-x) % (N:ℤ)) % (N:ℤ) = z
    rw [Int.add_emod_emod,add_sub_cancel,Int.emod_eq_of_lt (mem_axis.mp hz).1 (mem_axis.mp hz).2]
  · refine card_le_card_of_injOn (fun x => (x,(x-z) % (N:ℤ))) ?_
      (fun _ _ _ _ e => congrArg Prod.fst e)
    intro x hx
    refine mem_filter.mpr ⟨mem_product.mpr ⟨hx,wrap_mem hn _⟩,?_⟩
    change (x - (x-z) % (N:ℤ)) % (N:ℤ) = z
    rw [Int.sub_emod_emod,sub_sub_cancel,Int.emod_eq_of_lt (mem_axis.mp hz).1 (mem_axis.mp hz).2]

#print axioms separate
#print axioms full
end Queens.Audit168
