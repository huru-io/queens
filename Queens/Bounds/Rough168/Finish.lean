import Queens.Bounds.Rough168.Pad

namespace Queens.Rough168
open Audit159 Audit168 Torus21

/-- Remaining finite assertion on actual retained sets, with the physical board evidence supplied. -/
def Build : Prop :=
  ∀ (b : Input) (h : ℕ) (R : Keep),
    540000000 ≤ b.n → 9*b.pins.length ≤ b.n →
    b.n ≤ 10000000*h → 5000000*h ≤ b.n →
    20 < (b.n+h).minFac → Odd ((b.n:ℤ)+h) →
    Balanced b.n b.pins.length h R →
    (cells (b.n+h) R).toList ⊆ Common.pool b.n b.pins →
    (∀ a, IsAxis a → ∀ z ∈ indices b.n, z ∉ b.pins.map (coord a) →
      (a,z) ∈ (labels R).toList) →
    0 < b.m → (1/20000000 : ℝ) * ((b.n:ℝ)-b.pins.length+h) ≤ h →
    Nonempty (Plan b.frame b.E (1/20000000) 5000002)

theorem plans (make : Build) : Audit159.Fractional (1/9) := by
  refine ⟨1/20000000,5000002,540000000,by norm_num,by norm_num,?_⟩
  intro b hn hr
  obtain ⟨h,lo,hi,rough,odd⟩ := choose b.n hn
  have rate : 9*b.pins.length ≤ b.n := by
    exact_mod_cast (show 9*(b.pins.length:ℝ) ≤ b.n by linarith)
  obtain ⟨R,bal,allowed,axes⟩ := retain (valid b) h
  apply make b h R hn rate lo hi rough odd bal allowed axes
  · unfold Input.m; omega
  · have l : (b.n:ℝ) ≤ 10000000*h := by exact_mod_cast lo
    linarith [Nat.cast_nonneg (α:=ℝ) b.pins.length, Nat.cast_nonneg (α:=ℝ) h]

theorem complete (make : Build) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C → 9 * C.length ≤ n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c :=
  Audit159.ninth (plans make)

#print axioms plans
#print axioms complete
end Queens.Rough168
