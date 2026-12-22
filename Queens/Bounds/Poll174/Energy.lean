import Queens.Bounds.Poll174.Counts

namespace Queens.Poll174
open Finset

private theorem linear_sum (k : ℕ) : 2*(∑ t ∈ range k, t) + k = k^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linarith only [ih]

private theorem quadratic_sum (k : ℕ) : 6*(∑ t ∈ range k, t^2) + 3*k^2 = 2*k^3+k := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ]
    linarith only [ih]

private theorem truncation (k r : ℕ) (le : r ≤ k) :
    r^2 + 2*(∑ t ∈ range k, min t r) + r = 2*k*r := by
  induction k with
  | zero => simp [show r=0 by omega]
  | succ k ih =>
    rw [sum_range_succ]
    by_cases h : r ≤ k
    · rw [min_eq_right h]
      linarith only [ih h]
    · have hr : r = k+1 := by omega
      have eq : (∑ t ∈ range k, min t r) = ∑ t ∈ range k, t :=
        sum_congr rfl fun t ht => min_eq_left ((mem_range.mp ht).le.trans (by omega))
      rw [eq,min_eq_left (show k ≤ r by omega),hr]
      linarith only [linear_sum k]

private theorem errors (k H : ℕ) :
    (∑ t ∈ range k, if t=0 then 0 else H^2) = (k-1)*H^2 := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [sum_range_succ,ih]
    cases k with
    | zero => simp
    | succ k => simp [Nat.succ_mul]

variable {N : ℕ} [NeZero N]

/-- Sum the clipped representation inequalities with no slack charged at level zero. -/
theorem energy (A B : Finset (ZMod N)) (k H : ℕ) (ha : A.card = k) (hb : B.card = k)
    (lower : ∀ t : ℕ, 0 < t → t ≤ k → 4*t*(k+k) ≤ 4*clip A B t + 4*t*t + H^2) :
    6 * (∑ x, (rep A B x)^2) ≤ 2*(2*k^3+k) + 3*(k-1)*H^2 := by
  have truncated := sum_congr (s₁:=univ) rfl
    (fun x _ => truncation k (rep A B x) ((bound A B x).trans hb.le))
  rw [sum_add_distrib,sum_add_distrib,← mul_sum,sum_comm (s:=univ) (t:=range k),
    ← mul_sum,total,ha,hb] at truncated
  have step (t : ℕ) (ht : t ∈ range k) :
      4*t*(k+k) ≤ 4*clip A B t + 4*t^2 + (if t=0 then 0 else H^2) := by
    by_cases h : t=0
    · simp [h]
    rw [ite_eq_right h]
    linarith only [lower t (Nat.pos_of_ne_zero h) (mem_range.mp ht).le]
  have s := sum_le_sum step
  rw [sum_add_distrib,sum_add_distrib,← sum_mul,← mul_sum,← mul_sum,← mul_sum,errors] at s
  unfold clip at s
  linarith only [s,truncated,congrArg (fun x => x*k) (linear_sum k),quadratic_sum k]

#print axioms energy
end Queens.Poll174
