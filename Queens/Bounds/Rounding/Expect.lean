import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.Order.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Averages over independent bits

A finite weighted average over all assignments `X : ι → Bool`, each bit `1`
with weight `p`. Nothing probabilistic is used: an "expectation" is a finite
sum, and the only fact needed is that it factorizes over distinct labels.
The centred bit is `cen p b = [b] - p`.
-/

namespace Queens.Rounding

open Finset

variable {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- Weight of one bit. -/
def wt (p : ℝ) (b : Bool) : ℝ := if b then p else 1 - p

/-- Weight of an assignment. -/
def W (p : ℝ) (X : ι → Bool) : ℝ := ∏ i, wt p (X i)

/-- Weighted average. -/
def Ex (p : ℝ) (f : (ι → Bool) → ℝ) : ℝ := ∑ X, W p X * f X

/-- Centred bit. -/
def cen (p : ℝ) (b : Bool) : ℝ := (if b then 1 else 0) - p

theorem wt_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : 0 ≤ wt p b := by
  cases b <;> simp [wt] <;> linarith

omit [DecidableEq ι] in
theorem W_nonneg {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (X : ι → Bool) : 0 ≤ W p X :=
  prod_nonneg (fun i _ => wt_nonneg h0 h1 (X i))

theorem sum_wt (p : ℝ) : ∑ b : Bool, wt p b = 1 := by
  simp [wt]

theorem sum_W (p : ℝ) : ∑ X : ι → Bool, W p X = 1 := by
  unfold W
  rw [← Fintype.prod_sum (fun (_ : ι) (b : Bool) => wt p b)]
  simp only [sum_wt, prod_const_one]

theorem abs_cen_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (b : Bool) : |cen p b| ≤ 1 := by
  cases b <;> simp [cen, abs_le] <;> constructor <;> linarith

theorem Ex_add (p : ℝ) (f g : (ι → Bool) → ℝ) :
    Ex p (fun X => f X + g X) = Ex p f + Ex p g := by
  simp [Ex, mul_add, sum_add_distrib]

theorem Ex_sum {α : Type*} (p : ℝ) (s : Finset α) (f : α → (ι → Bool) → ℝ) :
    Ex p (fun X => ∑ a ∈ s, f a X) = ∑ a ∈ s, Ex p (f a) := by
  simp only [Ex, mul_sum]
  exact sum_comm

theorem Ex_mul_const (p c : ℝ) (f : (ι → Bool) → ℝ) :
    Ex p (fun X => c * f X) = c * Ex p f := by
  simp only [Ex, mul_sum]
  exact sum_congr rfl (fun _ _ => by ring)

theorem Ex_const (p c : ℝ) : Ex (ι := ι) p (fun _ => c) = c := by
  simp [Ex, ← sum_mul, sum_W]

/-- Some assignment does no worse than the average. -/
theorem exists_le_Ex {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (f : (ι → Bool) → ℝ) :
    ∃ X, f X ≤ Ex p f := by
  by_contra h
  push Not at h
  have hpos : ∃ X ∈ (univ : Finset (ι → Bool)), 0 < W p X := by
    by_contra hz
    push Not at hz
    have : ∑ X : ι → Bool, W p X ≤ 0 := sum_nonpos (fun X _ => hz X (mem_univ _))
    rw [sum_W] at this
    linarith
  obtain ⟨X0, _, hX0⟩ := hpos
  have hlt : ∑ X : ι → Bool, W p X * Ex p f < ∑ X : ι → Bool, W p X * f X := by
    apply sum_lt_sum
    · intro X _
      exact mul_le_mul_of_nonneg_left (h X).le (W_nonneg h0 h1 X)
    · exact ⟨X0, mem_univ _, mul_lt_mul_of_pos_left (h X0) hX0⟩
  rw [← sum_mul, sum_W, one_mul] at hlt
  exact lt_irrefl _ (hlt.trans_le le_rfl |>.trans_eq rfl)

/-- Monotonicity. -/
theorem Ex_mono {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) {f g : (ι → Bool) → ℝ}
    (h : ∀ X, f X ≤ g X) : Ex p f ≤ Ex p g :=
  sum_le_sum (fun X _ => mul_le_mul_of_nonneg_left (h X) (W_nonneg h0 h1 X))

/-- The average of a product of centred bits factorizes by label. -/
theorem Ex_monomial {k : ℕ} (p : ℝ) (e : Fin k → ι) :
    Ex p (fun X => ∏ t, cen p (X (e t))) =
      ∏ i, ∑ b : Bool, wt p b * cen p b ^ (univ.filter (fun t => e t = i)).card := by
  have hfib : ∀ X : ι → Bool, ∏ t, cen p (X (e t)) =
      ∏ i, cen p (X i) ^ (univ.filter (fun t => e t = i)).card := by
    intro X
    rw [← prod_fiberwise' univ e (fun i => cen p (X i))]
    exact prod_congr rfl (fun i _ => prod_const _)
  simp only [Ex, W, hfib, ← prod_mul_distrib]
  exact (Fintype.prod_sum (fun i b => wt p b * cen p b ^
    (univ.filter (fun t => e t = i)).card)).symm

/-- A label used exactly once kills the average. -/
theorem Ex_monomial_eq_zero {k : ℕ} (p : ℝ) (e : Fin k → ι) {t0 : Fin k}
    (h : ∀ t, t ≠ t0 → e t ≠ e t0) : Ex p (fun X => ∏ t, cen p (X (e t))) = 0 := by
  rw [Ex_monomial]
  apply prod_eq_zero (mem_univ (e t0))
  have : (univ.filter (fun t => e t = e t0)) = {t0} := by
    ext t
    simp only [mem_filter, mem_univ, true_and, mem_singleton]
    constructor
    · intro ht; by_contra hne; exact h t hne ht
    · rintro rfl; rfl
  rw [this, card_singleton]
  simp [wt, cen]
  ring

/-- Any average of centred bits is at most one in size. -/
theorem abs_Ex_monomial_le {k : ℕ} {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (e : Fin k → ι) :
    |Ex p (fun X => ∏ t, cen p (X (e t)))| ≤ 1 := by
  rw [Ex_monomial, abs_prod]
  apply prod_le_one₀ (fun i _ => abs_nonneg _)
  intro i _
  calc |∑ b : Bool, wt p b * cen p b ^ (univ.filter (fun t => e t = i)).card|
      ≤ ∑ b : Bool, |wt p b * cen p b ^ (univ.filter (fun t => e t = i)).card| :=
        abs_sum_le_sum_abs _ _
    _ ≤ ∑ b : Bool, wt p b := by
        apply sum_le_sum
        intro b _
        rw [abs_mul, abs_pow, abs_of_nonneg (wt_nonneg h0 h1 b)]
        have := pow_le_one₀ (abs_nonneg (cen p b)) (abs_cen_le h0 h1 b)
          (n := (univ.filter (fun t => e t = i)).card)
        nlinarith [wt_nonneg h0 h1 b]
    _ = 1 := sum_wt p

end Queens.Rounding
