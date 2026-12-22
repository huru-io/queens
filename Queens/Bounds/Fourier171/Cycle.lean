import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.IntervalCases
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

namespace Queens.Fourier171
open Finset
noncomputable section

/-- Ranks start at zero. Exact rational constants throughout. -/
def price : ℕ → ℝ
  | 0 => 28320/10000
  | 1 => 26274/10000
  | 2 => 20808/10000
  | 3 => 15669/10000
  | _ => 153/100

def loss : ℕ → ℝ
  | 0 => 2383/10000
  | 1 => 294/1000
  | 2 => 5026/10000
  | 3 => 8/10
  | 4 => 974/1000
  | _ => 1062/1000

def scale : ℕ → ℝ
  | 0 => 2775001
  | 1 => 2501491
  | 2 => 1893634
  | 3 => 1358516
  | 4 => 853904
  | 5 => 563334
  | 6 => 361896
  | 7 => 249962
  | 8 => 179413
  | _ => 150379

def beta : ℝ := 56424/1000000
def weight : ℝ := 823/2000

theorem beta_pos : 0 < beta := by norm_num [beta]
theorem weight_pos : 0 < weight := by norm_num [weight]
theorem price_pos (i : ℕ) : 0 < price i := by unfold price; split <;> norm_num
theorem scale_pos (i : ℕ) : 0 < scale i := by unfold scale; split <;> norm_num

/-- Orient the ten-cycle 0,1,3,5,7,9,8,6,4,2 and back to 0. -/
def succ : ℕ → ℕ
  | 0 => 1 | 1 => 3 | 2 => 0 | 3 => 5 | 4 => 2
  | 5 => 7 | 6 => 4 | 7 => 9 | 8 => 6 | _ => 8

def pred : ℕ → ℕ
  | 0 => 2 | 1 => 0 | 2 => 4 | 3 => 1 | 4 => 6
  | 5 => 3 | 6 => 8 | 7 => 5 | 8 => 9 | _ => 7

def share (i j : ℕ) : ℝ := 1 - scale j / scale i

/-- Scale a single off-diagonal pair by any two positive numbers. -/
theorem edge (u v x y : ℝ) (hu : 0 < u) (hv : 0 < v) :
    (1-v/u)*x^2 + (1-u/v)*y^2 ≤ (x-y)^2 := by
  have e : (x-y)^2 - ((1-v/u)*x^2 + (1-u/v)*y^2) = (v*x-u*y)^2/(u*v) := by
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ (div_nonneg (sq_nonneg _) (mul_pos hu hv).le))

/-- This is a rowwise rational check of the scaled matrix. -/
theorem row (i : ℕ) (hi : i < 10) :
    beta + 1/price i ≤ loss i + weight * (share i (succ i) + share i (pred i)) := by
  interval_cases i <;> norm_num [share,scale,succ,pred,beta,price,loss,weight]

def grad (x : ℕ → ℝ) : ℝ :=
  (x 0 - x 1)^2 + (∑ i ∈ range 8, (x i - x (i+2))^2) + (x 8 - x 9)^2

theorem orient (x : ℕ → ℝ) :
    (∑ i ∈ range 10, (x i - x (succ i))^2) = grad x := by
  norm_num [grad,sum_range_succ,succ]
  ring

theorem reverse (x : ℕ → ℝ) :
    (∑ i ∈ range 10, share i (pred i) * (x i)^2) =
      ∑ i ∈ range 10, share (succ i) i * (x (succ i))^2 := by
  norm_num [sum_range_succ,succ,pred]
  ring

theorem ten (x : ℕ → ℝ) :
    (∑ i ∈ range 10, (beta + 1/price i) * (x i)^2) ≤
      (∑ i ∈ range 10, loss i * (x i)^2) + weight * grad x := by
  have e : (∑ i ∈ range 10, (share i (succ i) + share i (pred i)) * (x i)^2) ≤ grad x := by
    simp only [add_mul,sum_add_distrib]
    rw [reverse x,← sum_add_distrib,← orient x]
    exact sum_le_sum fun i _ => edge _ _ _ _ (scale_pos i) (scale_pos (succ i))
  refine le_trans (sum_le_sum (s := range 10) (fun i hi =>
    mul_le_mul_of_nonneg_right (row i (mem_range.mp hi)) (sq_nonneg (x i)))) ?_
  simp only [add_mul,mul_assoc,sum_add_distrib,← mul_sum] at e ⊢
  exact add_le_add le_rfl (mul_le_mul_of_nonneg_left e weight_pos.le)

#print axioms edge
#print axioms row
#print axioms ten
end
end Queens.Fourier171
