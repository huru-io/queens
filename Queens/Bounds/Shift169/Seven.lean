import Queens.Bounds.Shift169.Growth

namespace Queens.Shift169
open Finset Endpoint168
open scoped Pointwise
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def ball (f g : G → ℝ) (r : ℝ) := univ.filter fun u => √(distSq f g u) ≤ r

theorem chain (rough : 1000 < N.minFac) (f g l : G → ℝ) (x y : ℝ)
    (a : (ball f g x).Nonempty) (b : (ball g l y).Nonempty) :
    (ball f l (x+y)).Nonempty ∧
    (#(ball f l (x+y)) = N ∨
      1000*(#(ball f g x) + #(ball g l y)) ≤ 1000* #(ball f l (x+y)) + N) ∧
    #(ball f g x) ≤ #(ball f l (x+y)) := by
  have sub : ball f g x + ball g l y ⊆ ball f l (x+y) := by
    intro s hs
    obtain ⟨u,hu,v,hv,rfl⟩ := mem_add.mp hs
    exact mem_filter.mpr ⟨mem_univ _,(steps f g l u v).trans
      (add_le_add (mem_filter.mp hu).2 (mem_filter.mp hv).2)⟩
  have le := (card_le_card_add_right (s:=ball f g x) b).trans (card_le_card sub)
  refine ⟨card_pos.mp ((card_pos.mpr a).trans_le le),?_,le⟩
  have hi := card_le_univ (ball f l (x+y))
  rw [ZMod.card] at hi
  have le' := card_le_card sub
  by_cases lt : #(ball f g x + ball g l y) < N
  · have := growth rough _ _ a b lt
    omega
  · omega

theorem seven (rough : 1000 < N.minFac) (f g : G → ℝ) (r : ℝ)
    (a : (ball f g r).Nonempty) :
    #(ball f g (7*r)) = N ∨ 7000 * #(ball f g r) ≤ 1000 * #(ball f g (7*r)) + 6*N := by
  have e : -(ball f g r) = ball g f r := by
    ext u
    have eq : distSq f g (-u) = distSq g f u := reverse_step g f u
    simp [ball,eq]
  have b : (ball g f r).Nonempty := by rw [← e]; exact a.neg
  have m : #(ball g f r) = #(ball f g r) := by rw [← e,card_neg]
  obtain ⟨c2,u2,t2⟩ := chain rough f g f _ _ a b
  obtain ⟨c3,u3,t3⟩ := chain rough f f g _ _ c2 a
  obtain ⟨c4,u4,t4⟩ := chain rough f g f _ _ c3 b
  obtain ⟨c5,u5,t5⟩ := chain rough f f g _ _ c4 a
  obtain ⟨c6,u6,t6⟩ := chain rough f g f _ _ c5 b
  obtain ⟨c7,u7,t7⟩ := chain rough f f g _ _ c6 a
  have h : #(ball f g (7*r)) ≤ N := by simpa using card_le_univ (ball f g (7*r))
  rw [show 7*r = r+r+r+r+r+r+r by ring] at h ⊢
  omega

theorem tail (rough : 1000 < N.minFac) (f g : G → ℝ) (S : Finset G)
    (dense : 1111*N ≤ 10000*S.card) (t : ℝ) (ht : 0 ≤ t) :
    #(univ.filter fun u => t < distSq f g u) ≤
      7 * #(S.filter fun u => t < 49*distSq f g u) + 2283*N/10000 := by
  let r := √t/7
  have eq : ball f g (7*r) = univ.filter fun u => distSq f g u ≤ t := by
    have e : 7*r = √t := by unfold r;ring
    ext u
    simp [ball,e,Real.sqrt_le_sqrt_iff ht]
  have small : (S.filter fun u => 49*distSq f g u ≤ t) ⊆ ball f g r := by
    intro u hu
    have h := (mem_filter.mp hu).2
    apply mem_filter.mpr
    refine ⟨mem_univ _,Real.sqrt_le_iff.mpr ⟨by unfold r; positivity,?_⟩⟩
    unfold r
    rw [div_pow,Real.sq_sqrt ht]
    linarith
  have c := card_le_card small
  have s := card_filter_add_card_filter_not (s:=S) (fun u => 49*distSq f g u ≤ t)
  have l := card_filter_add_card_filter_not (s:=univ) (fun u => distSq f g u ≤ t)
  simp only [not_le,card_univ,ZMod.card] at l s
  rw [← eq] at l
  by_cases h : (ball f g r).Nonempty
  · have := seven rough f g r h
    omega
  · have : #(ball f g r) = 0 := card_eq_zero.mpr (not_nonempty_iff_eq_empty.mp h)
    omega

#print axioms seven
#print axioms tail
end
end Queens.Shift169
