import Mathlib.Analysis.Real.Sqrt
import Mathlib.Data.ZMod.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel
import Mathlib.Tactic.FieldSimp

/-! Energy of a dense family of translates, with missing positions on both sides. -/
namespace Queens.Endpoint168
open Finset
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def distSq (f g : G → ℝ) (s : G) : ℝ := ∑ x, (f x - g (x+s))^2

theorem posSq (f g : G → ℝ) (s : G) : 0 ≤ distSq f g s :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem translate (v : G → ℝ) (a : G) : (∑ x, v (x+a)) = ∑ x, v x :=
  Equiv.sum_comp (Equiv.addRight a) v

theorem steps (f g l : G → ℝ) (a b : G) :
    √(distSq f l (a+b)) ≤ √(distSq f g a) + √(distSq g l b) := by
  let F (x : G) := f x - g (x+a)
  let H (x : G) := g (x+a) - l ((x+a)+b)
  have h : ∑ x, H x ^ 2 = distSq g l b :=
    translate (fun x => (g x - l (x+b))^2) a
  have hh := Real.sum_mul_le_sqrt_mul_sqrt univ F H
  rw [h, show ∑ x, F x^2 = distSq f g a from rfl] at hh
  have e : distSq f l (a+b) = distSq f g a + distSq g l b + 2 * ∑ x, F x * H x := by
    rw [← h, mul_sum, distSq, distSq, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro x _
    unfold F H
    rw [add_assoc]
    ring
  refine Real.sqrt_le_iff.mpr ⟨by positivity,?_⟩
  rw [e,add_sq,Real.sq_sqrt (posSq f g a),Real.sq_sqrt (posSq g l b)]
  linarith

theorem reverse_step (f g : G → ℝ) (a : G) : distSq g f (-a) = distSq f g a := by
  unfold distSq
  rw [← translate (fun x => (g x - f (x + -a))^2) a]
  apply sum_congr rfl
  intro x _
  simp only [add_neg_cancel_right]
  ring

theorem zeros (f : G → ℝ) (Z : Finset G) (hz : ∀ x ∈ Z, f x = 0) :
    2 * (Z.card : ℝ) * ∑ x, (f x)^2 ≤ ∑ u, distSq f f u := by
  let L (x y : G) := if x ∈ Z then (f y)^2 else 0
  have left : (∑ x, ∑ y, L x y) = Z.card * ∑ y, (f y)^2 := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun y _ => by simp [L]
  have right : (∑ x, ∑ y, L y x) = Z.card * ∑ y, (f y)^2 := by rw [sum_comm]; exact left
  rw [show 2 * (Z.card:ℝ) * ∑ x, (f x)^2 = (∑ x, ∑ y, L x y) + ∑ x, ∑ y, L y x by
        rw [left,right]; ring, ← sum_add_distrib]
  unfold distSq
  rw [sum_comm (s := (univ : Finset G)) (t := (univ : Finset G)) (f := fun u x => (f x - f (x+u))^2)]
  apply sum_le_sum
  intro x _
  have aux : (∑ u, (f x - f (x+u))^2) = ∑ y, (f x - f y)^2 :=
    Equiv.sum_comp (Equiv.addLeft x) (fun y => (f x - f y)^2)
  rw [aux, ← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hx : x ∈ Z <;> by_cases hy : y ∈ Z
  · simp [L,hx,hy,hz x hx,hz y hy]
  · simp [L,hx,hy,hz x hx]
  · simp [L,hx,hy,hz y hy]
  · simp [L,hx,hy,sq_nonneg]

omit [NeZero N] in
theorem many_good (S : Finset G) (v : G → ℝ) (nv : ∀ i, 0 ≤ v i)
    (p : 0 < (S.card:ℝ)) :
    ∃ B : Finset G, S.card ≤ 2 * B.card ∧
      ∀ b ∈ B, v b ≤ 2 * (∑ s ∈ S, v s) / S.card := by
  classical
  let E := ∑ s ∈ S, v s
  let B := S.filter fun b => v b ≤ 2 * E / S.card
  have sub : B ⊆ S := filter_subset _ _
  refine ⟨B,?_, fun b hb => (mem_filter.mp hb).2⟩
  by_contra! small
  have small' : S.card < 2 * (S \ B).card := by rw [card_sdiff_of_subset sub]; omega
  have smallR : (S.card:ℝ) < 2 * (S \ B).card := by exact_mod_cast small'
  have he : 0 ≤ E := sum_nonneg fun i _ => nv i
  have hle : E ≤ ∑ _i ∈ S \ B, 2 * E / S.card := by
    rw [sum_const, nsmul_eq_mul, ← mul_div_assoc, le_div_iff₀ p]
    nlinarith [mul_le_mul_of_nonneg_left smallR.le he]
  have hlt : ∑ _i ∈ S \ B, 2 * E / S.card < ∑ i ∈ S \ B, v i := by
    apply sum_lt_sum_of_nonempty (card_pos.mp (by omega))
    intro i hi
    obtain ⟨h1,h2⟩ := mem_sdiff.mp hi
    exact lt_of_not_ge fun e => h2 (mem_filter.mpr ⟨h1,e⟩)
  exact (hle.trans_lt hlt).not_ge (sum_le_sum_of_subset_of_nonneg sdiff_subset fun i _ _ => nv i)

theorem side_bound (f : G → ℝ) (Z : Finset G) (hz : ∀ x ∈ Z, f x = 0)
    {d : ℝ} (hd : 0 ≤ d) (h : ∀ u, √(distSq f f u) ≤ 40 * (√d + √d)) :
    2 * (Z.card:ℝ) * ∑ x, (f x)^2 ≤ N * (6400*d) := by
  refine (zeros f Z hz).trans ?_
  calc
    _ ≤ ∑ _u : G, 6400*d := by
      refine sum_le_sum fun i _ => ?_
      have := (Real.sqrt_le_iff.mp (h i)).2
      exact this.trans_eq (by ring_nf; rw [Real.sq_sqrt hd])
    _ = _ := by simp [ZMod.card]

theorem step_cost (f g : G → ℝ) (a b : G) (d : ℝ)
    (ha : distSq f g a ≤ d) (hb : distSq f g b ≤ d) :
    √(distSq f f (a-b)) ≤ √d + √d := by
  rw [sub_eq_add_neg]
  apply (steps f g f a (-b)).trans
  rw [reverse_step]
  exact add_le_add (Real.sqrt_le_sqrt ha) (Real.sqrt_le_sqrt hb)

#print axioms steps
#print axioms zeros
#print axioms many_good
#print axioms side_bound
#print axioms step_cost
end
end Queens.Endpoint168
