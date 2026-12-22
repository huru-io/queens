import Queens.Bounds.Endpoint168.Link

namespace Queens.Endpoint168
open Finset
noncomputable section

/-- One link after the two input functions have been reindexed by units. -/
structure Pair (N k : ℕ) where
  S : Finset (ZMod N)
  Z : Finset (ZMod N)
  W : Finset (ZMod N)
  f : ZMod N → ℝ
  g : ZMod N → ℝ
  size : S.card = k
  left : Z.card = k
  right : W.card = k
  hz : ∀ x ∈ Z, f x = 0
  hw : ∀ x ∈ W, g x = 0

variable {N k : ℕ} [NeZero N]

def Pair.energy (p : Pair N k) : ℝ := ∑ s ∈ p.S, distSq p.f p.g s
def Pair.mass (p : Pair N k) : ℝ :=
  (∑ x, (p.f x)^2) + ∑ x, (p.g x)^2

theorem Pair.lower (p : Pair N k) (dense : N ≤ 10 * k)
    (rough : 20 < N.minFac) :
    (N:ℝ) * p.mass ≤ 1280000 * p.energy := by
  have hh := link p.S p.Z p.W (by rwa [p.size]) rough
    (p.left.trans p.size.symm) (p.right.trans p.size.symm) p.f p.g p.hz p.hw
  rw [p.size] at hh
  change (k:ℝ)^2 * p.mass ≤ 12800 * N * p.energy at hh
  have den : (N:ℝ) ≤ 10 * k := by exact_mod_cast dense
  have m : 0 ≤ p.mass := by exact add_nonneg (sum_nonneg fun _ _ => sq_nonneg _) (sum_nonneg fun _ _ => sq_nonneg _)
  have lo : (N:ℝ)^2 ≤ (10 * (k:ℝ))^2 := by gcongr
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  apply le_of_mul_le_mul_left _ hn
  linarith only [hh,mul_le_mul_of_nonneg_right lo m]

/-- Conditional on the incidence accounting and multiplicity, in both density regimes. -/
theorem margin (P : Fin 12 → Pair N k) (rough : 20 < N.minFac)
    (n h : ℕ) (eq : N = n+h) (rate : 9*k ≤ n) (pad : 5000000*h ≤ n)
    (mass form : ℝ) (nn : 0 ≤ mass)
    (mult : (∑ i, (P i).mass) = 6 * mass)
    (pay : ((N:ℝ) - 9*k - 6*h)*mass + (∑ i, (P i).energy) ≤ form) :
    59 * (n:ℝ) * mass ≤ 16000000 * form := by
  have e : (N:ℝ) = n+h := by exact_mod_cast eq
  have r : 9*(k:ℝ) ≤ n := by exact_mod_cast rate
  have a : 5000000*(h:ℝ) ≤ n := by exact_mod_cast pad
  by_cases d : N ≤ 10*k
  · have t := sum_le_sum (s := univ) (fun i _ => (P i).lower d rough)
    rw [← mul_sum, ← mul_sum,mult] at t
    linarith only [t,pay,mul_le_mul_of_nonneg_right r nn,mul_le_mul_of_nonneg_right a nn,
      congrArg (fun z => z*mass) e, mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nn]
  · have d' : 10*(k:ℝ) ≤ N := by exact_mod_cast (le_of_not_ge d)
    have t : 0 ≤ ∑ i, (P i).energy :=
      sum_nonneg fun _ _ => sum_nonneg fun _ _ => posSq _ _ _
    linarith only [t,pay,mul_le_mul_of_nonneg_right d' nn,mul_le_mul_of_nonneg_right a nn,
      congrArg (fun z => z*mass) e, mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) nn,
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) n) nn]

#print axioms Pair.lower
#print axioms margin
end
end Queens.Endpoint168
