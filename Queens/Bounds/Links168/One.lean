import Mathlib.Tactic.LinearCombination
import Queens.Bounds.Links168.Core

namespace Queens.Links168
open Finset Torus21 Torus21.Kind Audit168 Endpoint168
noncomputable section

variable {N n k h : ℕ} {R : Keep} {a b c : Kind}

local notation "G" => ZMod N

def castTo (N : ℕ) (x : ℤ) : ZMod N := x

theorem castInj (N : ℕ) : Set.InjOn (castTo N) (axis N) := by
  intro z hz w hw eq
  exact axis_congr hz hw ((ZMod.intCast_eq_intCast_iff z w N).mp eq)

def Scale (N : ℕ) (t : ℤ) (x : ℤ) : ZMod N := (t:ZMod N) * x

theorem scaleInj (odd : Odd (N:ℤ)) (t : ℤ)
    (ht : t = 1 ∨ t = -1 ∨ t = 2 ∨ t = -2) :
    Set.InjOn (Scale N t) (axis N) := by
  obtain ⟨z,hz⟩ := odd
  have zero : 2*(z:G) + 1 = 0 := by
    have eq := congrArg (fun v : ℤ => (v:G)) hz
    simpa using eq.symm
  have inv : ∃ v : G, v * (t:G) = 1 := by
    rcases ht with rfl|rfl|rfl|rfl
    · exact ⟨1,by simp⟩
    · exact ⟨-1,by simp⟩
    · exact ⟨-z,by push_cast; linear_combination -zero⟩
    · exact ⟨z,by push_cast; linear_combination -zero⟩
  obtain ⟨v,hv⟩ := inv
  intro x hx w hw eq
  apply castInj N hx hw
  change (x:G) = (w:G)
  have e := congrArg (fun u : G => v*u) eq
  simpa only [Scale,← mul_assoc,hv,one_mul] using e

def liftFn (N : ℕ) (L : ℤ → ZMod N) (f : ℤ → ℝ) (t : ZMod N) : ℝ :=
  ∑ x ∈ axis N, if L x = t then f x else 0

theorem lift_apply {L : ℤ → G} (hl : Set.InjOn L (axis N))
    (f : ℤ → ℝ) {u : ℤ} (hu : u ∈ axis N) :
    liftFn N L f (L u) = f u := by
  unfold liftFn
  rw [sum_eq_single_of_mem u hu]
  · simp
  intro x hx ne
  exact ite_eq_right fun e => ne (hl hx hu e)

variable [NeZero N]

theorem reindex {L : ℤ → G} (hl : Set.InjOn L (axis N))
    (F : G → ℝ) : (∑ x, F x) = ∑ u ∈ axis N, F (L u) := by
  have full : (axis N).image L = univ := by
    refine eq_of_subset_of_card_le (subset_univ _) ?_
    rw [card_image_of_injOn hl,card_axis,card_univ,ZMod.card]
  rw [← full, sum_image hl]

theorem lifted_norm {L : ℤ → G} (hl : Set.InjOn L (axis N)) (f : ℤ → ℝ) :
    (∑ x, (liftFn N L f x)^2) = ∑ u ∈ axis N, (f u)^2 := by
  rw [reindex hl]
  exact sum_congr rfl fun u hu => by rw [lift_apply hl f hu]

/-- An exact coordinate change on a single energy, with the deleted third
labels restricted to the chosen subset. -/
theorem converted (odd : Odd (N:ℤ)) (ne : a ≠ c) (y : Vec)
    (L T : ℤ → G) (hl : Set.InjOn L (axis N)) (ht : Set.InjOn T (axis N))
    (law : ∀ p : Point, L (atLine N a p) + T (atLine N c p) = castTo N (atLine N b p))
    (D : Finset ℤ) (sub : D ⊆ axis N) :
    (∑ t ∈ D.image T, distSq (liftFn N L (y a)) (liftFn N (castTo N) (y b)) t) =
      ∑ p ∈ grid N, if atLine N c p ∈ D then
        (y a (atLine N a p) - y b (atLine N b p))^2 else 0 := by
  let H (u v : ℤ) := if v ∈ D then
    (liftFn N L (y a) (L u) - liftFn N (castTo N) (y b) (L u + T v))^2 else (0:ℝ)
  have inv : D = (axis N).filter (fun t => t ∈ D) := by
    ext v
    simp only [mem_filter]
    exact ⟨fun hv => ⟨sub hv,hv⟩,And.right⟩
  calc
    _ = ∑ v ∈ D, ∑ u ∈ axis N,
          (liftFn N L (y a) (L u) - liftFn N (castTo N) (y b) (L u + T v))^2 := by
      rw [sum_image (ht.mono (show (D : Set ℤ) ⊆ axis N from sub))]
      exact sum_congr rfl fun v _ => reindex hl _
    _ = ∑ u ∈ axis N, ∑ v ∈ axis N, H u v := by
      rw [sum_comm]
      refine sum_congr rfl fun u _ => ?_
      unfold H
      rw [← sum_filter,← inv]
    _ = ∑ p ∈ grid N, H (atLine N a p) (atLine N c p) := (split_grid odd ne H).symm
    _ = _ := by
      apply sum_congr rfl
      intro p hp
      unfold H
      rw [law p, lift_apply hl _ (inside hp a), lift_apply (castInj N) _ (inside hp b)]

/-- A link's two zero sets and a shift set are chosen from actual deletions. -/
theorem one (odd : Odd (N:ℤ)) (del : ∀ a, k ≤ #(axis N \ R a))
    (y : Vec) (zero : ZeroOut R y) (ne : a ≠ c)
    (L T : ℤ → G) (hl : Set.InjOn L (axis N)) (ht : Set.InjOn T (axis N))
    (law : ∀ p : Point, L (atLine N a p) + T (atLine N c p) = castTo N (atLine N b p)) :
    ∃ P : Pair N k, P.mass = norm2 N y a + norm2 N y b ∧ P.energy ≤ loss N R y a b c := by
  obtain ⟨D,ds,dk⟩ := exists_subset_card_eq (del c)
  obtain ⟨U,us,uk⟩ := exists_subset_card_eq (del a)
  obtain ⟨V,vs,vk⟩ := exists_subset_card_eq (del b)
  have d : D ⊆ axis N := ds.trans sdiff_subset
  have u : U ⊆ axis N := us.trans sdiff_subset
  have v : V ⊆ axis N := vs.trans sdiff_subset
  refine ⟨⟨D.image T,U.image L,V.image (castTo N),liftFn N L (y a),
    liftFn N (castTo N) (y b),?_,?_,?_,?_,?_⟩,?_,?_⟩
  · exact (card_image_of_injOn (ht.mono d)).trans dk
  · exact (card_image_of_injOn (hl.mono u)).trans uk
  · exact (card_image_of_injOn ((castInj N).mono v)).trans vk
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [lift_apply hl _ (u hi)]
    exact zero a i (mem_sdiff.mp (us hi)).2
  · intro z hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    rw [lift_apply (castInj N) _ (v hi)]
    exact zero b i (mem_sdiff.mp (vs hi)).2
  · exact congrArg₂ (· + ·) (lifted_norm hl (y a)) (lifted_norm (castInj N) (y b))
  · exact (converted odd ne y L T hl ht law D d).le.trans (sum_le_sum fun p _ => by
      unfold edge
      by_cases hm : atLine N c p ∈ D
      · simp [hm,(mem_sdiff.mp (ds hm)).2]
      · simp only [ite_eq_right hm]
        split <;> simp [sq_nonneg])

#print axioms converted
#print axioms one

end
end Queens.Links168
