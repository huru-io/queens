import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith

/-! Finite layer cake. Comparing the cardinalities of all strict upper level sets
suffices to compare the weighted sums. No integration or order statistics. -/
namespace Queens.Shift169
open Finset

private theorem split_top {α : Type} (A : Finset α) (f : α → ℝ)
    (s : Finset ℝ) (m t : ℝ) (ht : 0 ≤ t)
    (vals : ∀ x ∈ A, 0 < f x → f x ∈ s)
    (hi : ∀ v ∈ s.erase m, v ≤ t) :
    (∑ x ∈ A, f x) = (∑ x ∈ A, min t (f x)) +
      ((A.filter (fun x => t < f x)).card : ℝ) * (m - t) := by
  have h : ∀ x ∈ A, f x = min t (f x) + (if t < f x then m-t else 0) := by
    intro x hx
    by_cases e : t < f x
    · have v : f x = m := by
        by_contra ne
        exact e.not_ge (hi _ (mem_erase.mpr ⟨ne,vals x hx (ht.trans_lt e)⟩))
      rw [min_eq_left e.le,ite_eq_left e]
      linarith
    · rw [min_eq_right (le_of_not_gt e),ite_eq_right e,add_zero]
  rw [sum_congr rfl h,sum_add_distrib,← sum_filter,sum_const,nsmul_eq_mul]

private theorem bounded {α β : Type} (A : Finset α) (B : Finset β) (r : ℕ)
    (e : ℕ) (s : Finset ℝ) (M : ℝ) (f : α → ℝ) (g : β → ℝ)
    (nn : ∀ x ∈ A, 0 ≤ f x) (ng : ∀ x ∈ B, 0 ≤ g x)
    (tail : ∀ t : ℝ, 0 ≤ t →
      (A.filter (fun x => t < f x)).card ≤ r * (B.filter (fun x => t < g x)).card + e)
    (left : ∀ x ∈ A, 0 < f x → f x ∈ s)
    (right : ∀ x ∈ B, 0 < g x → g x ∈ s)
    (pos : ∀ v ∈ s, 0 < v) (mp : 0 ≤ M) (top : ∀ v ∈ s, v ≤ M) :
    (∑ x ∈ A, f x) ≤ (r:ℝ) * (∑ x ∈ B, g x) + e*M := by
  induction s using Finset.strongInductionOn generalizing M f g with
  | _ s ih =>
    by_cases non : s.Nonempty
    · let m := s.max' non
      have mem : m ∈ s := s.max'_mem non
      let T := insert (0 : ℝ) (s.erase m)
      have z : (0 : ℝ) ∈ T := mem_insert_self _ _
      let t := T.max' ⟨0,z⟩
      have tm : t ∈ T := T.max'_mem _
      have ht : 0 ≤ t := le_max' _ _ z
      have hi : ∀ v ∈ s.erase m, v ≤ t := fun v hv => le_max' T v (mem_insert_of_mem hv)
      have hm : t ≤ m := by
        rcases mem_insert.mp tm with e|e
        · rw [e]; exact (pos _ mem).le
        · exact le_max' s t (mem_erase.mp e).2
      have clip (v : ℝ) (hv : 0 < v → v ∈ s) (h : 0 < min t v) : min t v ∈ s.erase m := by
        by_cases cmp : t ≤ v
        · rw [min_eq_left cmp]
          exact (mem_insert.mp tm).resolve_left (ne_of_gt (lt_min_iff.mp h).1)
        · have e := lt_of_not_ge cmp
          rw [min_eq_right e.le]
          exact mem_erase.mpr ⟨(e.trans_le hm).ne,hv (lt_min_iff.mp h).2⟩
      have tt : ∀ u : ℝ, 0 ≤ u →
          (A.filter (fun x => u < min t (f x))).card ≤
            r * (B.filter (fun x => u < min t (g x))).card + e := by
        intro u hu
        by_cases c : u < t
        · simpa only [lt_min_iff,c,true_and] using tail u hu
        · simp [lt_min_iff,c]
      have recu := ih (s.erase m) (erase_ssubset mem) t (fun x => min t (f x)) (fun x => min t (g x))
        (fun x hx => le_min ht (nn x hx)) (fun x hx => le_min ht (ng x hx)) tt
        (fun x hx => clip _ (left x hx)) (fun x hx => clip _ (right x hx))
        (fun v hv => pos _ (mem_erase.mp hv).2) ht hi
      have cast : ((A.filter (fun x => t < f x)).card:ℝ) ≤
          (r:ℝ) * ((B.filter (fun x => t < g x)).card:ℝ) + e := by exact_mod_cast tail t ht
      rw [split_top A f s m t ht left hi,split_top B g s m t ht right hi,mul_add]
      have step := mul_le_mul_of_nonneg_right cast (sub_nonneg.mpr hm)
      have upper := mul_le_mul_of_nonneg_left (top m mem) (Nat.cast_nonneg (α:=ℝ) e)
      linarith only [step,upper,recu]
    · have empty : ∀ x ∈ A, f x = 0 := by
        intro x hx
        exact le_antisymm (le_of_not_gt fun e => non ⟨_,left x hx e⟩) (nn x hx)
      rw [sum_eq_zero empty]
      exact add_nonneg (mul_nonneg (Nat.cast_nonneg r) (sum_nonneg ng)) (mul_nonneg (Nat.cast_nonneg e) mp)
/-- Let M ≥ 0 bound the first of two finite nonnegative families from above. For natural numbers r and e, suppose that for every t ≥ 0 the first family has at most r times as many entries strictly above t as the second, plus e. Then the first sum is at most r times the second sum plus eM. -/
theorem layer_general {α β : Type} (A : Finset α) (B : Finset β) (r e : ℕ)
    (f : α → ℝ) (g : β → ℝ)
    (nn : ∀ x ∈ A, 0 ≤ f x) (ng : ∀ x ∈ B, 0 ≤ g x)
    (M : ℝ) (top : ∀ x ∈ A, f x ≤ M) (mp : 0 ≤ M)
    (tail : ∀ t : ℝ, 0 ≤ t →
      (A.filter (fun x => t < f x)).card ≤ r * (B.filter (fun x => t < g x)).card + e) :
    (∑ x ∈ A, f x) ≤ (r:ℝ) * (∑ x ∈ B, g x) + e*M := by
  let g' := fun x => min M (g x)
  have t' : ∀ t : ℝ, 0 ≤ t →
      (A.filter (fun x => t < f x)).card ≤ r * (B.filter (fun x => t < g' x)).card + e := by
    intro t ht
    by_cases h : t < M
    · simpa only [g',lt_min_iff,h,true_and] using tail t ht
    have em : A.filter (fun x => t < f x) = ∅ := by
      apply eq_empty_of_forall_notMem
      intro x hx
      obtain ⟨ha,hf⟩ := mem_filter.mp hx
      exact h (hf.trans_le (top x ha))
    simp [em]
  have up : (∑ x ∈ B, g' x) ≤ ∑ x ∈ B, g x := sum_le_sum fun _ _ => min_le_right _ _
  refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_left up (Nat.cast_nonneg r)) (le_refl ((e:ℝ)*M)))
  apply bounded A B r e ((A.image f ∪ B.image g').filter (fun v => 0 < v)) M f g' nn
    (fun x hx => le_min mp (ng x hx)) t'
  · exact fun x hx p => mem_filter.mpr ⟨mem_union_left _ (mem_image_of_mem f hx),p⟩
  · exact fun x hx p => mem_filter.mpr ⟨mem_union_right _ (mem_image_of_mem g' hx),p⟩
  · exact fun _ hv => (mem_filter.mp hv).2
  · exact mp
  · intro v hv
    rcases mem_union.mp (mem_filter.mp hv).1 with a | b
    · obtain ⟨x,hx,rfl⟩ := mem_image.mp a
      exact top x hx
    · obtain ⟨x,_,rfl⟩ := mem_image.mp b
      exact min_le_left _ _

theorem layer_slack {α β : Type} (A : Finset α) (B : Finset β)
    (f : α → ℝ) (g : β → ℝ) (nn : ∀ x ∈ A, 0 ≤ f x) (ng : ∀ x ∈ B, 0 ≤ g x)
    (r : ℕ) (M : ℝ) (top : ∀ x ∈ A, f x ≤ M) (mpos : 0 ≤ M)
    (tail : ∀ t : ℝ, 0 ≤ t →
      (A.filter (fun x => t < f x)).card ≤ 7 * (B.filter (fun x => t < g x)).card + r) :
    (∑ x ∈ A, f x) ≤ 7 * (∑ x ∈ B, g x) + r * M := by
  simpa using layer_general A B 7 r f g nn ng M top mpos tail

theorem layer {α β : Type} (A : Finset α) (B : Finset β)
    (f : α → ℝ) (g : β → ℝ)
    (nn : ∀ x ∈ A, 0 ≤ f x) (ng : ∀ x ∈ B, 0 ≤ g x)
    (tail : ∀ t : ℝ, 0 ≤ t →
      (A.filter (fun x => t < f x)).card ≤ 10 * (B.filter (fun x => t < g x)).card) :
    (∑ x ∈ A, f x) ≤ 10 * ∑ x ∈ B, g x := by
  have top : ∀ x ∈ A, f x ≤ ∑ z ∈ A, f z := fun x hx => single_le_sum nn hx
  simpa using layer_general A B 10 0 f g nn ng _ top (sum_nonneg nn) (by simpa using tail)

#print axioms layer_general
#print axioms layer_slack
#print axioms layer
end Queens.Shift169
