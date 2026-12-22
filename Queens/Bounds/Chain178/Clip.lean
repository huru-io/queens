import Queens.Bounds.Chain178.Checks
import Queens.Bounds.Chain178.Triple
namespace Queens.Chain178
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def c (x : ℝ) := min (1-x) (318/1000)

theorem splitCut (x : ℝ) : c x = 318/1000 ∨ c x = 1-x :=
  (min_choice (1-x) (318/1000)).symm

theorem clips (u : ℕ → ℝ) (h : Profile u) (shift : Profile (fun i => u (2*i)))
    (a : 195/10000 ≤ c (u 1)) (b : 195/10000 ≤ c (u 2))
    (d : 195/10000 ≤ c (u 4)) (e : 195/10000 ≤ c (u 8))
    (ab : 97/1000 ≤ c (u 1)+c (u 2)) (bd : 97/1000 ≤ c (u 2)+c (u 4))
    (de : 97/1000 ≤ c (u 4)+c (u 8)) :
    3588/10000 ≤ c (u 1)+2*c (u 2)+c (u 4) ∧
    75/100 ≤ c (u 1)+2*c (u 2)+2*c (u 4)+c (u 8) := by
  constructor
  · rcases splitCut (u 2) with v|v
    · linarith only [v,a,d]
    rcases splitCut (u 1) with x|x
    · linarith only [x,b,d]
    rcases splitCut (u 4) with y|y
    · linarith only [y,a,b]
    linarith only [trial0 u h,x,v,y]
  · rcases splitCut (u 2) with v|v
    · linarith only [v,a,de,d]
    rcases splitCut (u 4) with w|w
    · linarith only [w,e,ab,b]
    rcases splitCut (u 1) with x|x <;> rcases splitCut (u 8) with y|y
    · linarith only [x,y,bd]
    · have h2 := trial2 _ shift
      linarith only [x,v,w,y,h2]
    · linarith only [x,v,w,y,trial3 u h]
    · linarith only [x,v,w,y,trial1 u h]
end
end Queens.Chain178
