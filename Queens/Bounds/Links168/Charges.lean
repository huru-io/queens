import Queens.Bounds.Links168.Definition

namespace Queens.Links168
open Finset Torus21 Torus21.Kind Audit168 Endpoint168
noncomputable section

variable {N n k h : ℕ} {R : Keep} {a b c : Kind}

def charges (N : ℕ) (R : Keep) (y : Vec) : ℝ :=
  loss N R y col plus row +
  loss N R y col minus row +
  loss N R y plus minus row +
  loss N R y row plus col +
  loss N R y row minus col +
  loss N R y plus minus col +
  loss N R y row col plus +
  loss N R y row minus plus +
  loss N R y col minus plus +
  loss N R y row col minus +
  loss N R y row plus minus +
  loss N R y col plus minus

end
end Queens.Links168
