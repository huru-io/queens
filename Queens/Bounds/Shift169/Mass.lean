import Queens.Bounds.Endpoint168.Link

namespace Queens.Shift169
open Finset Endpoint168
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def allCost (f g : G → ℝ) := ∑ u, distSq f g u

theorem all_eq (f g : G → ℝ) :
    allCost f g = ∑ x, ∑ y, (f x - g y)^2 := by
  unfold allCost distSq
  rw [sum_comm]
  exact sum_congr rfl fun x _ => Equiv.sum_comp (Equiv.addLeft x) (fun y => (f x - g y)^2)

theorem from_zeros (f g : G → ℝ) (Z W : Finset G)
    (hz : ∀ x ∈ Z, f x = 0) (hw : ∀ x ∈ W, g x = 0) :
    (W.card:ℝ)*(∑ x, (f x)^2) + (Z.card:ℝ)*(∑ x, (g x)^2) ≤ allCost f g := by
  let L (x y : G) := if y ∈ W then (f x)^2 else 0
  let R (x y : G) := if x ∈ Z then (g y)^2 else 0
  have left : (∑ x, ∑ y, L x y) = W.card * ∑ x, (f x)^2 := by
    rw [mul_sum]
    exact sum_congr rfl fun x _ => by simp [L]
  have right : (∑ x, ∑ y, R x y) = Z.card * ∑ y, (g y)^2 := by
    rw [sum_comm, mul_sum]
    exact sum_congr rfl fun y _ => by simp [R]
  rw [← left, ← right, ← sum_add_distrib, all_eq]
  apply sum_le_sum
  intro x _
  rw [← sum_add_distrib]
  apply sum_le_sum
  intro y _
  by_cases hx : x ∈ Z <;> by_cases hy : y ∈ W
  · simp [L,R,hx,hy,hz x hx,hw y hy]
  · simp [L,R,hx,hy,hz x hx]
  · simp [L,R,hx,hy,hw y hy]
  · simp [L,R,hx,hy,sq_nonneg]

theorem twice (f g : G → ℝ) (u : G) : (N:ℝ) * distSq f g u ≤ 2 * allCost f g := by
  let h (x : G) := g (x+u)
  have e : allCost f g = (N:ℝ) * ((∑ x, (f x)^2) + (∑ y, (h y)^2)) -
      2 * (∑ x, f x) * ∑ y, h y := by
    rw [all_eq]
    have eq (x : G) : (∑ y, (f x - g y)^2) = ∑ y, (f x - h y)^2 :=
      (translate (fun y => (f x - g y)^2) u).symm
    simp_rw [eq,sub_sq,sum_add_distrib,sum_sub_distrib]
    simp only [← mul_sum,← sum_mul,sum_const,card_univ,ZMod.card,nsmul_eq_mul]
    ring
  have cs := sum_mul_sq_le_sq_mul_sq (univ : Finset G) (fun _ => (1:ℝ)) (fun x => f x + h x)
  simp only [one_mul,one_pow,sum_const,card_univ,ZMod.card,nsmul_eq_mul,mul_one,sum_add_distrib] at cs
  have d : distSq f g u + (∑ x, (f x + h x)^2) =
      2 * ((∑ x, (f x)^2) + ∑ y, (h y)^2) := by
    unfold distSq
    rw [← sum_add_distrib, ← sum_add_distrib, mul_sum]
    apply sum_congr rfl
    intro x _
    unfold h
    ring
  rw [e]
  linarith only [congrArg (fun z => (N:ℝ)*z) d,cs,sq_nonneg ((∑ x, f x) - ∑ x, h x)]

#print axioms from_zeros
#print axioms twice
end
end Queens.Shift169
