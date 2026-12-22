import Queens.Bounds.Grid198.Arc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Queens.Ninth204
noncomputable section
def H (z : ℝ) : ℝ := 9614*z^1 - 84820*z^2 + 403968*z^3 - 1027512*z^4 + 1482624*z^5 - 1257984*z^6 + 622080*z^7 - 165888*z^8 + 18432*z^9
def radius (i : ℕ) : ℝ := (i:ℝ)*937/2000000000
def cutoff (i : ℕ) : ℝ := (6.28318 * radius i)^2/2 - (6.28318 * radius i)^4/24
end
end Queens.Ninth204
