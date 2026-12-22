import Queens.Bounds.Edge176.Adapter
import Queens.Bounds.Board171.Join

namespace Queens.Edge176
open Finset Links168 Audit168 Torus21 Mask173
noncomputable section

def Lines (δ β : ℝ) : Prop :=
  ∀ (N q : ℕ) [NeZero N], 1000 < N.minFac → Odd (N:ℤ) →
    1111*N ≤ 10000*q → 8*q ≤ N →
    ∀ D : Keep, (∀ i, D i ⊆ axis N) → (∀ i, #(D i) = q) →
    ∀ h : ZMod N, 2*h=1 → ∀ (a : Kind) (f : ZMod N → ℝ),
    (∀ k ∈ (D a).image (castTo N), f k = 0) →
    β * ((N:ℝ) * ∑ j, (f j)^2) ≤ ∑ k ∈ univ.erase (0:ZMod N),
      (payment δ D h a k * ‖coeff f k‖^2 + ((1-δ)/2)*(‖coeff f k‖ - ‖coeff f (2*k)‖)^2)

theorem half {N : ℕ} (odd : Odd (N:ℤ)) : ∃ h : ZMod N, 2*h = 1 := by
  obtain ⟨z,hz⟩ := odd
  have e : ((N:ℤ):ZMod N) = 2*(z:ZMod N)+1 := by
    rw [hz, Int.cast_add, Int.cast_mul, Int.cast_ofNat, Int.cast_one]
  rw [Int.cast_natCast,ZMod.natCast_self] at e
  exact ⟨-(z:ZMod N), by rw [mul_neg]; exact neg_eq_iff_add_eq_zero.mpr e.symm⟩

theorem maskBound (δ β : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) (lines : Lines δ β) :
    Board171.MaskBound β := by
  intro N q rough odd dense small T _ card y zero
  have : NeZero N := by
    constructor
    intro e
    subst N
    simp at rough
  obtain ⟨h,inv⟩ := half odd
  let D : Keep := fun i => axis N \ T i
  have sub : ∀ i, D i ⊆ axis N \ T i := fun _ => Subset.rfl
  have nz : 0 < q := by have := NeZero.pos N; omega
  apply of_lines δ lo hi odd h inv y sub card nz β
  intro a
  apply account_of_spectrum
  exact lines N q rough odd dense small D (fun _ => sdiff_subset) card h inv a _
    (lifted_zero y zero sub a)

#print axioms half
#print axioms maskBound
end
end Queens.Edge176
