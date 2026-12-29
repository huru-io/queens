import Queens.Bounds.Endpoint168.Cover
import Queens.Bounds.Endpoint168.Energy

namespace Queens.Endpoint168
open Finset
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- For `N.minFac > 20` and `k ≥ N/10` distinct shifts, the translation energy is
at least `k²/(12800 N)` times the sum of the two squared masses, provided each
endpoint vanishes on a set of size `k`. -/
theorem link (S Z W : Finset G) (dense : N ≤ 10 * S.card)
    (rough : 20 < N.minFac) (a : Z.card = S.card) (b : W.card = S.card)
    (f g : G → ℝ) (hz : ∀ x ∈ Z, f x = 0) (hw : ∀ x ∈ W, g x = 0) :
    (S.card : ℝ)^2 * ((∑ x, (f x)^2) + ∑ x, (g x)^2) ≤
      12800 * N * ∑ s ∈ S, distSq f g s := by
  let E := ∑ s ∈ S, distSq f g s
  have hN := NeZero.pos N
  have p : 0 < (S.card:ℝ) := by exact_mod_cast (by omega : 0 < S.card)
  obtain ⟨B,big,good⟩ := many_good S (distSq f g) (posSq f g) p
  have size : N ≤ 20 * B.card := by omega
  let d := 2*E / S.card
  have hd : 0 ≤ d := by
    have he : 0 ≤ E := sum_nonneg fun i _ => posSq f g i
    unfold d
    positivity
  have reach (v : G → ℝ)
      (unit : ∀ x ∈ B, ∀ y ∈ B, √(distSq v v (x-y)) ≤ √d + √d) :=
    global_cost B size rough (fun x => √(distSq v v x))
      (by simp [distSq]) (steps v v v) (√d + √d) (by positivity) unit
  have F := side_bound f Z hz hd (reach f fun x hx y hy =>
    step_cost f g x y d (good x hx) (good y hy))
  have H := side_bound g W hw hd (reach g fun x hx y hy => by
    rw [show x-y = -y - -x by abel]
    apply step_cost g f
    · rw [reverse_step]; exact good y hy
    · rw [reverse_step]; exact good x hx)
  rw [a] at F
  rw [b] at H
  have mul := mul_le_mul_of_nonneg_right (add_le_add F H) p.le
  have de : d * S.card = 2*E := div_mul_cancel₀ _ p.ne'
  change _ ≤ 12800 * (N:ℝ) * E
  linarith only [mul, congrArg (fun z : ℝ => (N:ℝ) * z) de]

#print axioms link
end
end Queens.Endpoint168
