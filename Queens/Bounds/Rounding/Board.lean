import Queens.Bounds.Rounding.Round
import Queens.Bounds.SparseRefundBoard

/-!
# The 10.168% completion theorem

This file feeds the Lean fractional step (`SparseRefundBoard`, core Lean) into
the rounding theorem `Frame.round`. For a legal placement of at most
`0.10168 n` queens on an `n × n` board, the fractional step gives integer
weights on the free cells, zero on attacked cells, with row and column sums in
a narrow band and every diagonal sum a linear margin below it. Scaled to
`[0, 1]`, these weights meet the hypotheses of `Frame.round` once `n` is large,
which gives a queen on every free row and column, none attacked by the given
queens and no two attacking each other.
-/

namespace Queens.Rounding.Board

open Finset
open Queens.SparseDescent (total)
open Queens.SparseRefundBoard (Instance A diag)
open Queens.SparseOrderDelete (Legal)

set_option linter.unusedSectionVars false

/-! ### Lists against finite sums -/

theorem total_range (f : ℕ → ℤ) (m : ℕ) :
    ((total (List.range m) f : ℤ) : ℝ) = ∑ j : Fin m, (f j : ℝ) := by
  induction m with
  | zero => simp [total]
  | succ m ih =>
    rw [Fin.sum_univ_castSucc]
    simp only [total, List.range_succ, List.map_append, List.sum_append, List.map_cons,
      List.map_nil, List.sum_cons, List.sum_nil, add_zero, Int.cast_add] at ih ⊢
    rw [ih]; simp

theorem total_filter {X : Type} (l : List X) (P : X → Bool) (g : X → ℤ) :
    total (l.filter P) g = total l (fun x => if P x then g x else 0) := by
  induction l with
  | nil => rfl
  | cons x xs ih =>
    simp only [total, List.filter_cons] at ih ⊢
    split <;> simp_all

theorem total_flatMap (xs ys : List ℕ) (h : ℕ × ℕ → ℤ) :
    total (Queens.SparseOrderPhysical.rectangle xs ys) h =
      total xs (fun i => total ys (fun j => h (i, j))) := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    simp only [Queens.SparseOrderPhysical.rectangle, total, List.flatMap_cons, List.map_append,
      List.sum_append, List.map_map, List.map_cons, List.sum_cons] at ih ⊢
    rw [ih]; rfl

theorem length_filter_range (P : ℕ → Bool) (m : ℕ) :
    (((List.range m).filter P).length : ℝ) = ∑ j : Fin m, (if P j then (1 : ℝ) else 0) := by
  have h : (((List.range m).filter P).length : ℤ) =
      total (List.range m) (fun j => if P j then 1 else 0) := by
    induction m with
    | zero => rfl
    | succ m ih =>
      simp only [total, List.range_succ, List.filter_append, List.length_append,
        List.map_append, List.sum_append] at ih ⊢
      rw [Nat.cast_add, ih]
      simp only [List.filter_cons, List.filter_nil]
      split <;> simp_all
  have := total_range (fun j => if P j then 1 else 0) m
  rw [← h] at this
  rw [show (((List.range m).filter P).length : ℝ) =
    ((((List.range m).filter P).length : ℤ) : ℝ) by simp, this]
  exact sum_congr rfl fun j _ => by split <;> simp

theorem sum_row {m : ℕ} (g : Cell m → ℝ) (i : Fin m) :
    ∑ e ∈ univ.filter (fun e : Cell m => e.1 = i), g e = ∑ j : Fin m, g (i, j) := by
  rw [sum_filter, Fintype.sum_prod_type]
  simp only
  rw [sum_eq_single i (fun b _ hb => by simp [hb]) (by simp)]
  simp

theorem sum_col {m : ℕ} (g : Cell m → ℝ) (j : Fin m) :
    ∑ e ∈ univ.filter (fun e : Cell m => e.2 = j), g e = ∑ i : Fin m, g (i, j) := by
  rw [sum_filter, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [sum_eq_single j (fun b _ hb => by simp [hb]) (by simp)]
  simp

/-! ### The instance as a frame with weights -/

end Queens.Rounding.Board

namespace Queens.SparseRefundBoard.Instance

open Finset Queens.Rounding Queens.Rounding.Board
open Queens.SparseDescent (total)
open Queens.SparseOrderDelete (Legal)

set_option linter.unusedSectionVars false

variable (b : Instance)

/-- Free rows and columns of the instance, in rank order. -/
def frame : Frame b.m where
  r i := b.r i
  c j := b.c j
  r_inj := fun i j h => Fin.ext (b.hr.injective i.2 j.2 h)
  c_inj := fun i j h => Fin.ext (b.hc.injective i.2 j.2 h)

/-- Common scale of the fractional step's final weights. -/
noncomputable def S : ℝ := ((b.board.m ^ b.board.rounds : ℤ) : ℝ) * (2 * 6567168)

/-- Final weights of the fractional step, scaled into `[0, 1]`. -/
noncomputable def wt (e : Cell b.m) : ℝ := ((b.board.run b.board.rounds).w e.1 e.2 : ℝ) / b.S

/-- Free cells not attacked by the given queens. -/
def E : Finset (Cell b.m) := univ.filter (fun e => Legal b.pins (b.r e.1) (b.c e.2))

/-- Common lower end of the row and column sums, scaled. -/
noncomputable def T : ℝ :=
  ((b.board.m ^ b.board.rounds * (A b.m - 64 * 6567168) + (b.board.run b.board.rounds).t : ℤ) : ℝ) /
    b.S

theorem Z_pos : (0 : ℤ) < b.board.m ^ b.board.rounds := pow_pos b.board.pos _

theorem S_pos : 0 < b.S := by
  have := b.Z_pos
  unfold S; have : (0 : ℝ) < ((b.board.m ^ b.board.rounds : ℤ) : ℝ) := by exact_mod_cast this
  positivity

theorem wt_mem (e : Cell b.m) : 0 ≤ b.wt e ∧ b.wt e ≤ 1 := by
  obtain ⟨h0, h1⟩ := b.run_cell b.board.rounds e.1.2 e.2.2
  have hS := b.S_pos
  unfold wt
  constructor
  · exact div_nonneg (by exact_mod_cast h0) hS.le
  · rw [div_le_one hS]; unfold S; exact_mod_cast h1

theorem wt_off {e : Cell b.m} (he : e ∉ b.E) : b.wt e = 0 := by
  have h : ¬ Legal b.pins (b.r e.1) (b.c e.2) := by simpa [E] using he
  unfold wt; rw [b.excluded b.board.rounds e.1.2 e.2.2 h]; simp

theorem sum_E (P : Cell b.m → Prop) [DecidablePred P] :
    ∑ e ∈ b.E.filter P, b.wt e = ∑ e ∈ univ.filter P, b.wt e := by
  refine sum_subset (filter_subset_filter _ (subset_univ _)) fun e he hn => ?_
  have : e ∉ b.E := fun h => hn (mem_filter.2 ⟨h, (mem_filter.1 he).2⟩)
  exact b.wt_off this

theorem row_sum (i : Fin b.m) :
    ∑ e ∈ b.E.filter (fun e => e.1 = i), b.wt e =
      ((Queens.SparseRefund.row b.board.ys (b.board.run b.board.rounds).w i : ℤ) : ℝ) / b.S := by
  rw [b.sum_E, sum_row]
  unfold Queens.SparseRefund.row
  rw [show b.board.ys = List.range b.m from rfl, total_range, div_eq_mul_inv, sum_mul]
  simp only [wt, div_eq_mul_inv]

theorem col_sum (j : Fin b.m) :
    ∑ e ∈ b.E.filter (fun e => e.2 = j), b.wt e =
      ((Queens.SparseRefund.col b.board.xs (b.board.run b.board.rounds).w j : ℤ) : ℝ) / b.S := by
  rw [b.sum_E, sum_col]
  unfold Queens.SparseRefund.col
  rw [show b.board.xs = List.range b.m from rfl, total_range, div_eq_mul_inv, sum_mul]
  simp only [wt, div_eq_mul_inv]

theorem line_sum (add : Bool) (d : ℤ) :
    ((Queens.SparseRefundIter.line (diag b.m b.r b.c (add, d)) (b.board.run b.board.rounds).w : ℤ) : ℝ) =
      ∑ e : Cell b.m, (if (if add then b.r e.1 + b.c e.2 else b.r e.1 - b.c e.2) = d then
        ((b.board.run b.board.rounds).w e.1 e.2 : ℝ) else 0) := by
  unfold Queens.SparseRefundIter.line diag Queens.SparseOrderPhysical.cells
  rw [total_filter, total_flatMap, total_range, Fintype.sum_prod_type]
  refine sum_congr rfl fun i _ => ?_
  rw [total_range]
  refine sum_congr rfl fun j _ => ?_
  simp only [Queens.SparseOrderPhysical.onLine, decide_eq_true_eq]
  split <;> simp_all

theorem S_eq : b.S = ((b.board.m ^ b.board.rounds : ℤ) : ℝ) * (2 * 6567168) := rfl

theorem t_nonneg : (0 : ℤ) ≤ (b.board.run b.board.rounds).t := (b.board.invariant _).inc

/-- Row and column sums lie in `[T, T + 32]`. -/
theorem row_band (i : Fin b.m) :
    b.T ≤ ∑ e ∈ b.E.filter (fun e => e.1 = i), b.wt e ∧
      ∑ e ∈ b.E.filter (fun e => e.1 = i), b.wt e ≤ b.T + 32 := by
  have h := (b.final_axes.1 i (List.mem_range.2 i.2))
  rw [b.row_sum]
  have hS := b.S_pos
  unfold T
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) hS.le
  · rw [div_add' _ _ _ hS.ne', div_le_div_iff_of_pos_right hS]
    have h2 : ((Queens.SparseRefund.row b.board.ys (b.board.run b.board.rounds).w i : ℤ) : ℝ) ≤
        (((b.board.m ^ b.board.rounds * A b.m + (b.board.run b.board.rounds).t : ℤ)) : ℝ) := by
      exact_mod_cast h.2
    rw [S_eq]; push_cast at h2 ⊢; linarith

theorem col_band (j : Fin b.m) :
    b.T ≤ ∑ e ∈ b.E.filter (fun e => e.2 = j), b.wt e ∧
      ∑ e ∈ b.E.filter (fun e => e.2 = j), b.wt e ≤ b.T + 32 := by
  have h := (b.final_axes.2 j (List.mem_range.2 j.2))
  rw [b.col_sum]
  have hS := b.S_pos
  unfold T
  constructor
  · exact div_le_div_of_nonneg_right (by exact_mod_cast h.1) hS.le
  · rw [div_add' _ _ _ hS.ne', div_le_div_iff_of_pos_right hS]
    have h2 : ((Queens.SparseRefund.col b.board.xs (b.board.run b.board.rounds).w j : ℤ) : ℝ) ≤
        (((b.board.m ^ b.board.rounds * A b.m + (b.board.run b.board.rounds).t : ℤ)) : ℝ) := by
      exact_mod_cast h.2
    rw [S_eq]; push_cast at h2 ⊢; linarith

theorem diag_sum (add : Bool) (d : ℤ) :
    ∑ e ∈ b.E.filter (fun e => (if add then b.r e.1 + b.c e.2 else b.r e.1 - b.c e.2) = d), b.wt e =
      ((Queens.SparseRefundIter.line (diag b.m b.r b.c (add, d)) (b.board.run b.board.rounds).w : ℤ) : ℝ) /
        b.S := by
  rw [b.sum_E, b.line_sum, sum_filter, div_eq_mul_inv, sum_mul]
  refine sum_congr rfl fun e _ => ?_
  split <;> simp [wt, div_eq_mul_inv]

/-- When the number of pins is at most 0.10168 n and there are at least
2,000,000,000 free rows, every scaled diagonal sum is at most
`T - ⌊m/5⌋ / (2 · 6567168)`. -/
theorem diag_band (density : 100000 * b.pins.length ≤ 10168 * b.n) (size : 2000000000 ≤ b.m)
    (add : Bool) (d : ℤ) :
    ∑ e ∈ b.E.filter (fun e => (if add then b.r e.1 + b.c e.2 else b.r e.1 - b.c e.2) = d), b.wt e ≤
      b.T - (((b.m : ℤ) / 5 : ℤ) : ℝ) / (2 * 6567168) := by
  have h := b.gap_10168 density size (add, d)
  dsimp only at h
  rw [b.diag_sum]
  have hS := b.S_pos
  have hZ : (0 : ℝ) < ((b.board.m ^ b.board.rounds : ℤ) : ℝ) := by exact_mod_cast b.Z_pos
  unfold T
  rw [le_sub_iff_add_le, div_add' _ _ _ hS.ne', div_le_div_iff_of_pos_right hS]
  have h2 : (((Queens.SparseRefundIter.line (diag b.m b.r b.c (add, d)) (b.board.run b.board.rounds).w +
      b.board.m ^ b.board.rounds * ((b.m : ℤ) / 5) : ℤ)) : ℝ) ≤
      ((b.board.m ^ b.board.rounds * (A b.m - 64 * 6567168) + (b.board.run b.board.rounds).t : ℤ) : ℝ) := by
    exact_mod_cast h
  rw [S_eq]
  have e : (((b.m : ℤ) / 5 : ℤ) : ℝ) / (2 * 6567168) *
      (((b.board.m ^ b.board.rounds : ℤ) : ℝ) * (2 * 6567168)) =
      ((b.board.m ^ b.board.rounds : ℤ) : ℝ) * (((b.m : ℤ) / 5 : ℤ) : ℝ) := by
    field_simp
  rw [e]; push_cast at h2 ⊢; linarith

theorem T_nonneg (hm : 320 ≤ b.m) : 0 ≤ b.T := by
  unfold T
  have hk : (0 : ℤ) ≤ A b.m - 64 * 6567168 := by
    have := Queens.SparseRefundBoard.padding b.m
    unfold A Queens.SparseRefundBoard.k at *; omega
  exact div_nonneg (by exact_mod_cast add_nonneg (mul_nonneg b.Z_pos.le hk) b.t_nonneg) b.S_pos.le

theorem T_ge : ((A b.m - 64 * 6567168 : ℤ) : ℝ) / (2 * 6567168) ≤ b.T := by
  unfold T
  rw [S_eq, div_le_div_iff₀ (by norm_num) (by have := b.S_pos; rw [S_eq] at this; exact this)]
  have hZ : (0 : ℝ) < ((b.board.m ^ b.board.rounds : ℤ) : ℝ) := by exact_mod_cast b.Z_pos
  have ht : (0 : ℝ) ≤ (((b.board.run b.board.rounds).t : ℤ) : ℝ) := by exact_mod_cast b.t_nonneg
  push_cast; nlinarith

theorem T_le : b.T ≤ b.m := by
  have hm := b.positive.1
  have h := (b.row_band ⟨0, hm⟩).1
  refine h.trans ?_
  calc ∑ e ∈ b.E.filter (fun e => e.1 = ⟨0, hm⟩), b.wt e
      ≤ ∑ e ∈ univ.filter (fun e : Cell b.m => e.1 = ⟨0, hm⟩), (1 : ℝ) :=
        sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ (subset_univ _))
          (fun e _ _ => zero_le_one) |>.trans' (sum_le_sum fun e _ => (b.wt_mem e).2)
    _ = b.m := by rw [sum_row]; simp

/-- Every free row and column keeps at least three quarters of its cells. -/
theorem E_row (i : Fin b.m) : (3 / 4 : ℝ) * b.m ≤ (#(b.E.filter (fun e => e.1 = i)) : ℝ) := by
  have hcard : (#(b.E.filter (fun e => e.1 = i)) : ℝ) =
      ∑ j : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) := by
    calc (#(b.E.filter (fun e => e.1 = i)) : ℝ)
        = ∑ e ∈ b.E.filter (fun e => e.1 = i), (1 : ℝ) := by simp
      _ = ∑ e ∈ univ.filter (fun e : Cell b.m => e.1 = i), (if e ∈ b.E then (1 : ℝ) else 0) := by
          rw [← sum_filter]; congr 1; ext e; simp [and_comm]
      _ = _ := by rw [sum_row]; simp [E]
  have hh := b.board.holes.1 i (List.mem_range.2 i.2)
  have hl : (((List.range b.m).filter (b.board.H i)).length : ℝ) ≤ 2 * b.pins.length := by
    have : (((List.range b.m).filter (b.board.H i)).length : ℤ) ≤ 2 * b.pins.length := hh
    exact_mod_cast this
  rw [length_filter_range] at hl
  have hsum : ∑ j : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) =
      b.m - ∑ j : Fin b.m, (if b.board.H i j then (1 : ℝ) else 0) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    rw [show (b.m : ℝ) = ∑ _j : Fin b.m, (1 : ℝ) by simp]
    refine sum_congr rfl fun j _ => ?_
    have := b.legal i.2 j.2
    by_cases hH : b.board.H i j = true
    · have : ¬ Legal b.pins (b.r i) (b.c j) := fun hL => by
        rw [← this] at hL; simp [hH] at hL
      simp [hH, this]
    · have : Legal b.pins (b.r i) (b.c j) := this.1 (by simpa using hH)
      simp [hH, this]
  have hs : (8 : ℝ) * b.pins.length ≤ b.m := by exact_mod_cast b.small
  rw [hcard, hsum]; linarith

theorem E_col (j : Fin b.m) : (3 / 4 : ℝ) * b.m ≤ (#(b.E.filter (fun e => e.2 = j)) : ℝ) := by
  have hcard : (#(b.E.filter (fun e => e.2 = j)) : ℝ) =
      ∑ i : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) := by
    calc (#(b.E.filter (fun e => e.2 = j)) : ℝ)
        = ∑ e ∈ b.E.filter (fun e => e.2 = j), (1 : ℝ) := by simp
      _ = ∑ e ∈ univ.filter (fun e : Cell b.m => e.2 = j), (if e ∈ b.E then (1 : ℝ) else 0) := by
          rw [← sum_filter]; congr 1; ext e; simp [and_comm]
      _ = _ := by rw [sum_col]; simp [E]
  have hh := b.board.holes.2 j (List.mem_range.2 j.2)
  have hl : (((List.range b.m).filter (fun i => b.board.H i j)).length : ℝ) ≤ 2 * b.pins.length := by
    have : (((List.range b.m).filter (fun i => b.board.H i j)).length : ℤ) ≤ 2 * b.pins.length := hh
    exact_mod_cast this
  rw [length_filter_range] at hl
  have hsum : ∑ i : Fin b.m, (if Legal b.pins (b.r i) (b.c j) then (1 : ℝ) else 0) =
      b.m - ∑ i : Fin b.m, (if b.board.H i j then (1 : ℝ) else 0) := by
    rw [eq_sub_iff_add_eq, ← sum_add_distrib]
    rw [show (b.m : ℝ) = ∑ _i : Fin b.m, (1 : ℝ) by simp]
    refine sum_congr rfl fun i _ => ?_
    have := b.legal i.2 j.2
    by_cases hH : b.board.H i j = true
    · have : ¬ Legal b.pins (b.r i) (b.c j) := fun hL => by
        rw [← this] at hL; simp [hH] at hL
      simp [hH, this]
    · have : Legal b.pins (b.r i) (b.c j) := this.1 (by simpa using hH)
      simp [hH, this]
  have hs : (8 : ℝ) * b.pins.length ≤ b.m := by exact_mod_cast b.small
  rw [hcard, hsum]; linarith

end Queens.SparseRefundBoard.Instance
