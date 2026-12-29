import Queens.Bounds.Audit159.Uniform
import Queens.Bounds.Bridge135

/-! Real-valued compatible plans on ordinary boards.
Unlike SparseRefundBoard.Instance, this interface has no built-in density restriction. -/
namespace Queens.Audit159

open Finset Rounding Rounding.Board
open SparseOrderDelete (Legal rows cols free_axes)

structure Input where
  n : ℕ
  pins : Clues
  valid : Route100.Legal n pins

namespace Input
variable (b : Input)

def m := b.n - b.pins.length
def r := rows b.n b.pins
def c := cols b.n b.pins
def H := SparseRefundBoard.hole b.pins b.r b.c

theorem axes : SparseOrderPhysical.Sorted b.m b.r ∧ SparseOrderPhysical.Sorted b.m b.c ∧
    SparseOrderDelete.free b.pins b.r b.c b.m :=
  free_axes b.n b.pins (Audit135.pins_iff.mp b.valid).1 (Audit135.pins_iff.mp b.valid).2

def frame : Frame b.m where
  r i := b.r i
  c j := b.c j
  r_inj := fun i j h => Fin.ext (b.axes.1.injective i.2 j.2 h)
  c_inj := fun i j h => Fin.ext (b.axes.2.1.injective i.2 j.2 h)

def E : Finset (Cell b.m) := univ.filter (fun e => Legal b.pins (b.r e.1) (b.c e.2))

theorem legal {i j : ℕ} (hi : i < b.m) (hj : j < b.m) :
    b.H i j = false ↔ Legal b.pins (b.r i) (b.c j) := by
  have h := SparseOrderDelete.legal_iff b.pins b.axes.2.2 hi hj
  rw [Bool.not_eq_true] at h
  exact h.symm

theorem E_row (i : Fin b.m) : (b.m : ℝ) - 2 * b.pins.length ≤ (#(b.E.filter (fun e => e.1 = i)) : ℝ) := by
  have hcard : (#(b.E.filter (fun e => e.1 = i)) : ℝ) =
      ∑ j : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) := by
    calc (#(b.E.filter (fun e => e.1 = i)) : ℝ)
        = ∑ e ∈ b.E.filter (fun e => e.1 = i), (1 : ℝ) := by simp
      _ = ∑ e ∈ univ.filter (fun e : Cell b.m => e.1 = i), (if e ∈ b.E then (1 : ℝ) else 0) := by
          rw [← sum_filter]; congr 1; ext e; simp [and_comm]
      _ = _ := by rw [sum_row]; simp [E]
  have hh := (SparseRefundBoard.sparse b.axes.1 b.axes.2.1 b.pins).1 i (List.mem_range.2 i.2)
  have hl : (((List.range b.m).filter (b.H i)).length : ℝ) ≤ 2 * b.pins.length := by
    have : (((List.range b.m).filter (b.H i)).length : ℤ) ≤ 2 * b.pins.length := hh
    exact_mod_cast this
  rw [length_filter_range] at hl
  have hsum : ∑ j : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) =
      b.m - ∑ j : Fin b.m, (if b.H i j then (1 : ℝ) else 0) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    rw [show (b.m : ℝ) = ∑ _j : Fin b.m, (1 : ℝ) by simp]
    refine sum_congr rfl fun j _ => ?_
    have := b.legal i.2 j.2
    by_cases hH : b.H i j = true
    · have : ¬ Legal b.pins (b.r i) (b.c j) := fun hL => by
        rw [← this] at hL; simp [hH] at hL
      simp [hH, this]
    · have : Legal b.pins (b.r i) (b.c j) := this.1 (by simpa using hH)
      simp [hH, this]
  rw [hcard, hsum]; linarith

theorem E_col (j : Fin b.m) : (b.m : ℝ) - 2 * b.pins.length ≤ (#(b.E.filter (fun e => e.2 = j)) : ℝ) := by
  have hcard : (#(b.E.filter (fun e => e.2 = j)) : ℝ) =
      ∑ i : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) := by
    calc (#(b.E.filter (fun e => e.2 = j)) : ℝ)
        = ∑ e ∈ b.E.filter (fun e => e.2 = j), (1 : ℝ) := by simp
      _ = ∑ e ∈ univ.filter (fun e : Cell b.m => e.2 = j), (if e ∈ b.E then (1 : ℝ) else 0) := by
          rw [← sum_filter]; congr 1; ext e; simp [and_comm]
      _ = _ := by rw [sum_col]; simp [E]
  have hh := (SparseRefundBoard.sparse b.axes.1 b.axes.2.1 b.pins).2 j (List.mem_range.2 j.2)
  have hl : (((List.range b.m).filter (fun i => b.H i j)).length : ℝ) ≤ 2 * b.pins.length := by
    have : (((List.range b.m).filter (fun i => b.H i j)).length : ℤ) ≤ 2 * b.pins.length := hh
    exact_mod_cast this
  rw [length_filter_range] at hl
  have hsum : ∑ i : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) =
      b.m - ∑ i : Fin b.m, (if b.H i j then (1 : ℝ) else 0) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    rw [show (b.m : ℝ) = ∑ _i : Fin b.m, (1 : ℝ) by simp]
    refine sum_congr rfl fun i _ => ?_
    have := b.legal i.2 j.2
    by_cases hH : b.H i j = true
    · have : ¬ Legal b.pins (b.r i) (b.c j) := fun hL => by
        rw [← this] at hL; simp [hH] at hL
      simp [hH, this]
    · have : Legal b.pins (b.r i) (b.c j) := this.1 (by simpa using hH)
      simp [hH, this]
  rw [hcard, hsum]; linarith

theorem finish (Q : Finset (Cell b.m)) (rainbow : b.frame.Rainbow Q) (size : #Q = b.m)
    (incl : Q ⊆ b.E) : ∃ f, Completes b.n b.pins f := by
  refine Audit135.assemble b.valid Q size (fun e he => (mem_filter.mp (incl he)).2) ?_
  intro e he f hf ne
  obtain ⟨r,c,d⟩ := rainbow he hf ne
  exact ⟨r,c,fun h => d (Or.inl h),fun h => d (Or.inr h)⟩

end Input

/-- One cutoff for all inputs. The plan may depend on the actual pins. -/
theorem from_plan (ρ σ U : ℝ) (hr : ρ < 1/5) (hs : 0 < σ) :
    ∃ N : ℕ, ∀ b : Input, N ≤ b.n → (b.pins.length : ℝ) ≤ ρ * b.n →
      Plan b.frame b.E σ U → ∃ f, Completes b.n b.pins f := by
  let γ := (1 - 5 * ρ) / 2
  have hg : 0 < γ := by unfold γ; linarith
  obtain ⟨M, round⟩ := uniform γ σ U hg hs
  refine ⟨2*M,?_⟩
  intro b hn rate plan
  have h2 : (2 : ℝ) * b.pins.length ≤ b.n := by
    linarith [mul_le_mul_of_nonneg_right hr.le (Nat.cast_nonneg (α := ℝ) b.n),
      Nat.cast_nonneg (α := ℝ) b.n]
  have h2' : 2 * b.pins.length ≤ b.n := by exact_mod_cast h2
  have hm : M ≤ b.m := by unfold Input.m; omega
  have eq : (b.m : ℝ) + b.pins.length = b.n := by
    exact_mod_cast (show b.m + b.pins.length = b.n by unfold Input.m; omega)
  have le : (b.m : ℝ) ≤ b.n := by linarith [Nat.cast_nonneg (α := ℝ) b.pins.length]
  have deg : (1/2 + γ) * b.m ≤ (b.m : ℝ) - 2 * b.pins.length := by
    have h := mul_le_mul_of_nonneg_left le hg.le
    unfold γ at *
    linarith
  obtain ⟨Q,hq,c,s⟩ := round b.m b.frame b.E hm
    (fun i => deg.trans (b.E_row i)) (fun j => deg.trans (b.E_col j)) plan
  exact b.finish Q hq c s

/-- Uniform slack and peak for every sufficiently large ordinary board at rate ρ. -/
def Fractional (ρ : ℝ) : Prop :=
  ∃ (σ U : ℝ) (L : ℕ), 0 < σ ∧ 0 < U ∧
    ∀ b : Input, L ≤ b.n → (b.pins.length : ℝ) ≤ ρ * b.n → Nonempty (Plan b.frame b.E σ U)

/-- For ρ < 1/5, Conjecture F at ρ suffices for large-board completion at rate ρ. -/
theorem ordinary (ρ : ℝ) (hr : ρ < 1/5) (family : Fractional ρ) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C →
      (C.length : ℝ) ≤ ρ * n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c := by
  obtain ⟨σ,U,L,hs,_,plans⟩ := family
  obtain ⟨M,finish⟩ := from_plan ρ σ U hr hs
  refine ⟨max L M,?_⟩
  intro n C valid rate hn
  let b : Input := ⟨n,C,valid⟩
  obtain ⟨plan⟩ := plans b (le_trans (le_max_left _ _) hn) rate
  obtain ⟨f,h⟩ := finish b (le_trans (le_max_right _ _) hn) rate plan
  exact ⟨f,h,Audit135.column_cover h⟩

/-- This reduction assumes a uniform plan at 1/9. The later theorem
`Queens.Join168.ninth` gives large-board completion at that rate without this
hypothesis. -/
theorem ninth (family : Fractional (1/9)) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C → 9 * C.length ≤ n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c := by
  obtain ⟨N,h⟩ := ordinary (1/9) (by norm_num) family
  refine ⟨N,?_⟩
  intro n C ok rate hn
  have hrate : (9 : ℝ) * C.length ≤ n := by exact_mod_cast rate
  exact h n C ok (by linarith) hn

#print axioms Input.E_row
#print axioms Input.E_col
#print axioms Input.finish
#print axioms from_plan
#print axioms ordinary
#print axioms ninth
end Queens.Audit159
