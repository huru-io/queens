import Queens.Bounds.Realize201.Peak
import Queens.Bounds.Ninth204.Final

namespace Queens.Ninth204.Total
open Finset Connect192 Realize201
variable {N : ℕ} [NeZero N]

theorem upper (rough : 10000 < N.minFac) (S : Finset (ZMod N))
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N) :
    excess S < 2*(70027/100000) := by
  by_contra! h
  obtain ⟨a,nz,v⟩ := (threshold rough S dense small (70027/100000) (by norm_num)).mp h
  unfold four at v
  linarith only [v,Ninth204.peak S rough dense small a nz]

#print axioms upper
end Queens.Ninth204.Total
