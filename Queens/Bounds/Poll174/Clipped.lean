import Queens.Bounds.Poll174.Counts
import Queens.Bounds.Poll174.Overlap

namespace Queens.Poll174
open Finset
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem basic (A B : Finset G) (t : ℕ) (ht : 0 < t) (tb : t ≤ B.card) :
    t*A.card ≤ clip A B t := by
  apply Nat.le_of_mul_le_mul_left _ (show 0 < B.card by omega)
  rw [show B.card * (t*A.card) = t*(A.card*B.card) by ring,← total,clip,mul_sum,mul_sum]
  refine sum_le_sum fun x _ => ?_
  rcases le_total t (rep A B x) with h|h
  · rw [min_eq_left h,mul_comm B.card]
    exact Nat.mul_le_mul_left _ (bound A B x)
  · rw [min_eq_right h]
    exact Nat.mul_le_mul_right _ tb

theorem descend (A B : Finset G) (t : ℕ) (lt : #(A ∩ B) < t) :
    #(A ∪ B) * #(A ∩ B) + clip (A \ B) (B \ A) (t-#(A ∩ B)) ≤ clip A B t := by
  rw [← total,clip,clip,← sum_add_distrib]
  apply sum_le_sum
  intro x _
  rw [split A B x]
  have := bound (A ∪ B) (A ∩ B) x
  omega

theorem clipped (A B : Finset G) (t : ℕ) (ht : 0 < t)
    (ta : t ≤ A.card) (tb : t ≤ B.card) (small : A.card+B.card ≤ N) :
    4*t*(A.card+B.card) ≤ 4*clip A B t + 4*t*t + (N / N.minFac)^2 := by
  by_cases little : B.card ≤ N / N.minFac
  · have sq := Nat.pow_le_pow_left little 2
    have v := basic A B t ht tb
    have ss := sq_nonneg (2*(t:ℤ)-B.card)
    zify at sq v ⊢
    nlinarith only [sq,v,ss]
  obtain ⟨e,non,lt⟩ := overlap A B (card_pos.mp (by omega)) (by omega) (by omega)
  let D := B.image (fun b => b+e)
  have card : D.card = B.card :=
    card_image_of_injective _ (fun _ _ h => add_right_cancel h)
  change #(A ∩ D) < B.card at lt
  have hp : 0 < #(A ∩ D) := card_pos.mpr non
  have u := card_union_add_card_inter A D
  rw [← shift A B t e]
  change _ ≤ 4*clip A D t + 4*t*t + (N / N.minFac)^2
  by_cases i : t ≤ #(A ∩ D)
  · have recu := clipped (A ∪ D) (A ∩ D) t ht (by omega) i (by omega)
    have le : clip (A ∪ D) (A ∩ D) t ≤ clip A D t := by
      apply sum_le_sum
      intro x _
      rw [split A D x]
      omega
    rw [u,card] at recu
    omega
  · have c : #(A \ D) + #(A ∩ D) = A.card := by
      rw [card_sdiff,inter_comm D A]
      exact Nat.sub_add_cancel (card_le_card inter_subset_left)
    have d : #(D \ A) + #(A ∩ D) = D.card := by
      rw [card_sdiff]
      exact Nat.sub_add_cancel (card_le_card inter_subset_right)
    have recu := clipped (A \ D) (D \ A) (t-#(A ∩ D)) (by omega)
      (by omega) (by omega) (by omega)
    have lo := descend A D t (by omega)
    have te : t = t-#(A ∩ D) + #(A ∩ D) := by omega
    have ident : 4*t*(A.card+B.card)+4*(t-#(A ∩ D))*(t-#(A ∩ D)) =
        4*(t-#(A ∩ D))*(#(A \ D)+#(D \ A))+4*#(A ∪ D)*#(A ∩ D)+4*t*t := by
      have l : A.card+B.card = #(A \ D)+#(D \ A)+2*#(A ∩ D) := by omega
      have r : #(A ∪ D) = #(A \ D)+#(D \ A)+#(A ∩ D) := by omega
      generalize (t-#(A ∩ D)) = w at te ⊢
      rw [l,r,te]
      ring
    rw [Nat.mul_assoc 4 (#(A ∪ D))] at ident
    omega
termination_by B.card
decreasing_by
  · exact lt
  · exact (show #(D \ A) < B.card by omega)

#print axioms basic
#print axioms descend
#print axioms clipped
end Queens.Poll174
