import Queens.Bounds.Grid198.Arc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Queens.Peak201
noncomputable section
def H (z : ℝ) : ℝ := 2279*z-4240*z^2+2880*z^3-648*z^4
def radius (i : ℕ) : ℝ := (i:ℝ)*894/2000000000
def cutoff (i : ℕ) : ℝ := (6.28318 * radius i)^2/2 - (6.28318 * radius i)^4/24
end
end Queens.Peak201
