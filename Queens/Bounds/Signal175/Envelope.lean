import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Basic.Real.Basic

namespace Queens.Signal175
open Finset
structure Envelope (u : ℕ → ℝ) : Prop where
  bound : ∀ i < 10, 0 ≤ u i ∧ u i ≤ 1
  order : ∀ i < 9, u (i+1) ≤ u i
  mass : ∑ i ∈ range 10, u i ^ 4 ≤ 2501/1000
  edge : ∀ i j : ℕ, i+j+2 ≤ 10 → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    2*x*u i + 2*y*u j ≤ 1+x^2+y^2 + 2*x*y*u (i+j+1)

theorem tangent (x y : ℝ) : 4*y^3*x ≤ x^4 + 3*y^4 := by
  nlinarith only [mul_nonneg (sq_nonneg (x-y)) (add_nonneg (sq_nonneg (x+y))
    (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) (sq_nonneg y)))]

end Queens.Signal175
