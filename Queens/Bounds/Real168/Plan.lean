import Queens.Bounds.Real168.Normalize
import Queens.Bounds.Real168.Physical

namespace Queens.Real168
open Torus21 Torus21.Kind Audit168
open Audit159 (Input)

variable {b : Input} {h : ℕ} {R : Keep}

/-- Uniform ordinary plan from a real bounded response of the retained-label matrix.
The inverse and its coercivity certificate are separate inputs to this transfer. -/
theorem plan (bal : Balanced b.n b.pins.length h R)
    (allowed : (cells (b.n+h) R).toList ⊆ Common.pool b.n b.pins)
    (axes : ∀ a, IsAxis a → ∀ z ∈ indices b.n, z ∉ b.pins.map (coord a) →
      (a,z) ∈ (labels R).toList)
    (hm : 0 < b.m) (σ : ℝ) (slack : σ * ((b.n:ℝ)-b.pins.length+h) ≤ h)
    (y : ↥(labels R) → ℝ)
    (eq : ∀ i : ↥(labels R), (∑ j : ↥(labels R),
      (Torus21.gram (cells (b.n+h) R).toList (Torus21.hits ((b.n:ℤ)+h)) Prod.fst i.val j.val : ℝ) * y j) = 1)
    (price : ∀ i, 0 < y i ∧ 1 ≤ ((b.n:ℝ)-b.pins.length)*y i ∧ y i ≤ 5000002/(b.n:ℝ)) :
    Nonempty (Audit159.Plan b.frame b.E σ 5000002) := by
  have hM : 0 < (b.n:ℝ)-b.pins.length := by
    exact_mod_cast (show 0 < (b.n:ℤ)-b.pins.length by unfold Input.m at hm; omega)
  have se : System (b.n+h) y := by simpa only [System,Nat.cast_add] using eq
  have d := common_bound (y:=y) bal hM (fun i => (price i).2.1)
  have peak (p : Point) (hp : p ∈ cells (b.n+h) R) :
      0 ≤ normalized (b.n+h) y p ∧ normalized (b.n+h) y p ≤ 5000002 / b.m := by
    have e := cell_bounds d (U:=5000002/(b.n:ℝ)) (by positivity)
      (fun j => ⟨(price j).1,(price j).2.2⟩) hp
    have mm : (b.m:ℝ) ≤ b.n := by exact_mod_cast Nat.sub_le b.n b.pins.length
    exact ⟨e.1,e.2.trans (div_le_div_of_nonneg_left (by norm_num) (by positivity) mm)⟩
  refine realPlan allowed σ 5000002 (by norm_num) (normalized (b.n+h) y) peak ?_ ?_
  · intro a ax z hz free
    exact axes_one bal hM d se a ax (mem_labels.mp (Finset.mem_toList.mp (axes a ax z hz free)))
  · exact diagonal_bound bal hM d se (fun p hp => (peak p hp).1) σ slack

#print axioms plan
end Queens.Real168
