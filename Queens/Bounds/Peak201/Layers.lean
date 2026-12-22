import Queens.Bounds.Peak201.Minor
import Queens.Bounds.Peak201.Numerical
import Queens.Bounds.Grid198.Arc

namespace Queens.Peak201
open Finset Mask173 Prefix183
open Layer186 (phase value)
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def window (a : G) (i : ℕ) : Finset G :=
  univ.filter (fun x => 1-Real.cos (phase a x) < 1-Real.cos (2*Real.pi*radius (i+1)))

def delta (i : ℕ) := H (cutoff (i+1)) - H (cutoff i)
theorem delta_pos (i : ℕ) (hi : i ∈ range 200000) : 0 ≤ delta i :=
  sub_nonneg.mpr (rising _ _ (cut_nonneg _ (le_of_lt (mem_range.mp hi)))
    (cut_mono i (i+1) (by omega) (mem_range.mp hi))
    ((cut_max _ (mem_range.mp hi)).trans (by norm_num)))

theorem pointwise (a x : G) (n : ℕ) (hn : n ≤ 200000) :
    ∑ i ∈ range n, (if x ∈ window a i then 0 else delta i) ≤ H (1-Real.cos (phase a x)) := by
  have hx : 1-Real.cos (phase a x) ≤ 2 := by linarith only [Real.neg_one_le_cos (phase a x)]
  have zero : cutoff 0 = 0 := by norm_num [cutoff,radius]
  have base : H (cutoff 0) = 0 := by norm_num [zero,H]
  induction n with
  | zero =>
      rw [sum_range_zero,← base]
      exact minor _ _ hx (cut_max 0 (by decide)) (cut_nonneg _ (by decide)) (by rw [zero];exact sub_nonneg.mpr (Real.cos_le_one _))
  | succ n ih =>
      have small : n < 200000 := hn
      rw [sum_range_succ]
      split
      · rw [add_zero]; exact ih (by omega)
      · rename_i outside
        have rad := rad_bound (n+1) hn
        have t := taylor (radius (n+1)) rad.1 rad.2
        have h : cutoff (n+1) ≤ 1-Real.cos (phase a x) := by
          rw [cutoff,show (6.28318:ℝ) = 628318/100000 by norm_num]
          apply t.trans
          simp only [window,mem_filter,mem_univ,true_and,not_lt] at outside
          exact outside
        have p : ∑ i ∈ range n, (if x ∈ window a i then 0 else delta i) ≤
            ∑ i ∈ range n, delta i := by
          apply sum_le_sum
          intro i hi
          split
          · exact delta_pos i (mem_range.mpr ((mem_range.mp hi).trans small))
          · exact le_rfl
        unfold delta at p
        rw [sum_range_sub (fun i => H (cutoff i)),base,sub_zero] at p
        unfold delta
        linarith only [p,minor _ _ hx (cut_max (n+1) hn) (cut_nonneg _ hn) h]

theorem enough (rough : 10000 < N.minFac) (a : G) (ha : a ≠ 0) :
    76196/1000 ≤ value (range 200000) (window a) delta := by
  apply numerical.trans
  refine sum_le_sum fun i hi => ?_
  have hr := rad_bound (i+1) (mem_range.mp hi)
  have arc : ((window a i).card:ℝ)/N ≤ 2*radius (i+1)+1/10000 :=
    Grid198.arc rough a ha _ hr.1 (by linarith only [hr.2])
  change delta i * _ ≤ delta i * _
  apply mul_le_mul_of_nonneg_left _ (delta_pos i hi)
  apply sub_le_sub
  · apply pow_le_pow_left₀
    · linarith only [hr.2]
    · apply le_max_of_le_right
      apply sub_le_sub_left
      apply (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr
      exact (mul_le_mul_of_nonneg_right arc (by norm_num : (0:ℝ) ≤ 112136/1000000)).trans (by linarith only [hr.1])
  · norm_num

#print axioms delta_pos
#print axioms pointwise
#print axioms enough
end
end Queens.Peak201
