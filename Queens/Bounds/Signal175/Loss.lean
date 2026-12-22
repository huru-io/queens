import Queens.Bounds.Signal175.Prefixes
import Queens.Bounds.Signal175.Price
import Mathlib.Tactic.IntervalCases

namespace Queens.Signal175
open Finset
noncomputable section

def s : ℕ → ℝ
  | 0 => 0
  | 1 => 1915/100000
  | 2 => 9520/100000
  | 3 => 261/1000
  | 4 => 513/1000
  | i => 828/1000 + ((i:ℝ)-5)*(315/1000)

def jointSum (j : ℕ) : ℝ :=
  if j = 0 then 0 else if j ≤ 4 then s (j-1) + s (j+1) else 2*s j

theorem priceSum (j : ℕ) :
    (∑ i ∈ range j, Fourier171.Fifth.loss i) = 2*s j + 2*jointSum j := by
  induction j with
  | zero => norm_num [s,jointSum]
  | succ j ih =>
    rw [sum_range_succ,ih]
    by_cases hj : j < 5
    · interval_cases j <;> norm_num [s,jointSum,Fourier171.Fifth.loss]
    · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
      rw [add_comm 5 a]
      simp [s,jointSum,Fourier171.Fifth.loss,show ¬a+5 ≤ 4 by omega,
        show ¬a+5+1 ≤ 4 by omega]
      ring

theorem step (j : ℕ) : s (j+1) ≤ s j + 315/1000 := by
  by_cases hj : j < 5
  · interval_cases j <;> norm_num [s]
  · obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
    rw [add_comm 5 a]
    simp [s]
    linarith

theorem totalLoss (u : ℕ → ℝ) (h : Envelope u) (m : ℕ)
    (mass : (∑ i ∈ range m, 2*(u i)^2) ≤ 801/100) (j : ℕ) (hj : j ≤ m) :
    s j ≤ (j:ℝ) - ∑ i ∈ range j, u i := by
  by_cases sm : j ≤ 6
  · interval_cases j
    · norm_num [s]
    · have a := prefix1 u h; norm_num [s] at a ⊢; linarith only [a]
    · norm_num [s] at *;linarith only [prefix2 u h]
    · norm_num [s] at *;linarith only [prefix3 u h]
    · norm_num [s] at *;linarith only [prefix4 u h]
    · norm_num [s] at *;linarith only [prefix5 u h]
    · norm_num [s] at *;linarith only [prefix6 u h]
  have q := (sum_le_sum_of_subset_of_nonneg (range_mono hj)
    (f:=fun i => 2*(u i)^2) (fun i _ _ => by positivity)).trans mass
  have l : (∑ i ∈ range j, 3*u i) ≤ ∑ i ∈ range j, (2*(u i)^2 + 9/8) :=
    sum_le_sum fun i _ => by nlinarith only [sq_nonneg (u i-3/4)]
  rw [← mul_sum,sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at l
  have e : s j = 828/1000+((j:ℝ)-5)*(315/1000) := by
    obtain ⟨a,rfl⟩ := Nat.exists_eq_add_of_le (show 5 ≤ j by omega)
    rw [add_comm 5 a];rfl
  rw [e]
  linarith only [q,l,show (7:ℝ) ≤ j by exact_mod_cast (show 7 ≤ j by omega)]

theorem clipped (u : ℕ → ℝ) (h : Envelope u) (m : ℕ)
    (mass : (∑ i ∈ range m, 2*(u i)^2) ≤ 801/100)
    (sorted : ∀ i j, i ≤ j → j < m → u j ≤ u i) (j : ℕ) (hj : j ≤ m) :
    s j ≤ ∑ i ∈ range j, min (1-u i) (315/1000) := by
  induction j with
  | zero => simp [s]
  | succ j ih =>
    by_cases lt : 1-u j ≤ 315/1000
    · have p (i : ℕ) (hi : i ∈ range (j+1)) : min (1-u i) (315/1000) = 1-u i :=
        min_eq_left ((sub_le_sub_left (sorted i j (Nat.le_of_lt_succ (mem_range.mp hi)) hj) 1).trans lt)
      rw [sum_congr rfl p,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
      exact totalLoss u h m mass _ hj
    · rw [sum_range_succ,min_eq_right (le_of_not_ge lt)]
      exact (step j).trans (add_le_add (ih (by omega)) le_rfl)

#print axioms clipped
#print axioms priceSum
end
end Queens.Signal175
