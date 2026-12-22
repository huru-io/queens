import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Algebra.Field.GeomSum
namespace Queens.Sinc201
noncomputable section

def wave (d j i : ℕ) : ℂ :=
  Complex.exp (↑(-(2*Real.pi*(j:ℝ)*(i:ℝ)/(d:ℝ))) * Complex.I)

def mean (d k j : ℕ) : ℝ := ‖∑ i ∈ Finset.range k, wave d j i‖ / (k:ℝ)

end
end Queens.Sinc201
