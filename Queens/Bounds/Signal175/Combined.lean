import Queens.Bounds.Signal175.Selected
import Queens.Bounds.Joint177.Paired
import Queens.Bounds.Edge176.Adapter

namespace Queens.Signal175
open Finset Links168 Audit168 Torus21 Torus21.Kind Edge176 Mask173
noncomputable section
variable {N t : ℕ} [NeZero N]
local notation "G" => ZMod N

def cap : ℝ := 315/1000

theorem payments (rough : 1000 < N.minFac) (D : Keep)
    (dense : ∀ c, 1111*N ≤ 10000*#((D c).image (castTo N)))
    (small : ∀ c, 2*#((D c).image (castTo N)) ≤ N)
    (h : G) (inv : 2*h = 1) (a : Kind) (r : ℕ → G) (P : Pairs r t)
    (j : ℕ) (hj : j ≤ t) :
    ∑ i ∈ range j, Fourier171.Fifth.loss i ≤ ∑ i ∈ range j, payment cap D h a (r i) := by
  have nz := fun i (hi : i ∈ range j) => P.nz i (range_mono hj hi)
  have uniq := fun i (hi : i ∈ range j) k (hk : k ∈ range j) =>
    P.unique i (range_mono hj hi) k (range_mono hj hk)
  have single (c : Kind) := cost rough _ (dense c) (small c)
  have one (c : Kind) : s j ≤ ∑ i ∈ range j, cut cap D c (r i) := single c j r nz uniq
  have two (c : Kind) : jointSum j ≤
      ∑ i ∈ range j, (cut cap D c (r i)+cut cap D c (2*r i)) :=
    Joint177.paid rough (cut cap D c) s (single c) j r nz uniq
  have halfPay (c : Kind) : jointSum j ≤
      ∑ i ∈ range j, (cut cap D c (r i)+cut cap D c (h*r i)) :=
    Joint177.paidHalf rough (cut cap D c) s (single c) j r nz uniq h inv
  simp only [sum_add_distrib] at two halfPay
  rw [priceSum]
  cases a <;> simp only [payment,sum_add_distrib,← mul_sum]
  · linarith only [one col,halfPay plus,halfPay minus]
  · linarith only [one row,halfPay plus,halfPay minus]
  · linarith only [one minus,two row,two col]
  · linarith only [one plus,two row,two col]

#print axioms payments
end
end Queens.Signal175
