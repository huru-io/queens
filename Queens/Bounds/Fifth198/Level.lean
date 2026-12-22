import Queens.Bounds.Layer186.Energy

namespace Queens.Fifth198
noncomputable section
def level (z : ℝ) : ℝ := 354*z - 1024*z^2 + 1120*z^3
def radius (i : ℕ) : ℝ := (i:ℝ)*74/64000
def cutoff (i : ℕ) : ℝ := (6.28 * radius i)^2/2 - (6.28 * radius i)^4/24
end
end Queens.Fifth198
