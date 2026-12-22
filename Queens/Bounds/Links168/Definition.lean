import Queens.Bounds.Links168.Core

namespace Queens.Links168
open Finset Torus21 Torus21.Kind Audit168 Endpoint168
noncomputable section

variable {N n k h : ℕ} {R : Keep} {a b c : Kind}

def total (N : ℕ) (y : Vec) (a : Kind) := ∑ u ∈ axis N, y a u

def form (N : ℕ) (R : Keep) (y : Vec) : ℝ :=
  (∑ p ∈ cells N R, (y row (atLine N row p) + y col (atLine N col p) +
    y plus (atLine N plus p) + y minus (atLine N minus p))^2) -
  2 * (total N y row * total N y col + total N y row * total N y plus +
    total N y row * total N y minus + total N y col * total N y plus +
    total N y col * total N y minus + total N y plus * total N y minus)

end
end Queens.Links168
