import Queens.Bounds.Realize201.Peak
import Queens.Bounds.Boot203.Board

namespace Queens.Dense204
open Finset Mask173 Connect192
open Tight177 (cap)
noncomputable section
variable {N t : ℕ} [NeZero N]
local notation "G" => ZMod N

def pos (S : Finset G) (x : G) : ℝ := max (nu S x - 682/1000) 0

theorem all (S : Finset G) :
    (∑ x ∈ univ.erase (0:G), pos S x) = excess S := by
  rw [excess,active,sum_filter]
  refine sum_congr rfl fun x _ => ?_
  unfold pos
  split
  · exact max_eq_left (by linarith)
  · exact max_eq_right (by linarith)

def s (j : ℕ) : ℝ := if j ≤ 3 then Tight177.s j else (j:ℝ)*(318/1000)-708/1000

theorem cost (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 561449*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (r : ℕ → G) (P : Pairs r t) (j : ℕ) (hj : j ≤ t) :
    s j ≤ ∑ i ∈ range j, min (1-nu S (r i)) cap := by
  have old : 560684*N ≤ 5000001*#S := by omega
  unfold s
  split
  · apply Tight177.cost rough S old small
    · exact fun i hi => P.nz i (range_mono hj hi)
    · exact fun i hi k hk => P.unique i (range_mono hj hi) k (range_mono hj hk)
  have eq := pairSum (Arc175.unit (by omega : 1000 < N.minFac)) r P (pos S)
    (by intro a; unfold pos; rw [Connect192.sym])
  rw [all] at eq
  have le : (∑ i ∈ range j, pos S (r i)) ≤ ∑ i ∈ range t, pos S (r i) :=
    sum_le_sum_of_subset_of_nonneg (range_mono hj) (fun _ _ _ => le_max_right _ _)
  have val (x : G) : min (1-nu S x) cap = 318/1000 - pos S x := by
    unfold pos cap
    rcases le_total (nu S x) (682/1000) with h|h
    · rw [max_eq_right (by linarith), min_eq_right (by linarith), sub_zero]
    · rw [max_eq_left (by linarith), min_eq_left (by linarith)]
      ring
  simp only [val,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul]
  linarith only [Realize201.upper rough S old small,eq,le]

#print axioms all
#print axioms cost
end
end Queens.Dense204
