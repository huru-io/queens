import Queens.Bounds.Signal175.Linear
import Queens.Bounds.Signal175.Prefixes
import Queens.Bounds.Arc175.Rank
import Queens.Bounds.Poll174.Budget
import Queens.Bounds.Connect174.Line

namespace Queens.Signal175
open Finset Mask173
noncomputable section
variable {N m : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem actual (rough : 1000 < N.minFac) (S : Finset G)
    (dense : 1111*N ≤ 10000*#S) (small : 2*#S ≤ N)
    (l : ℕ → G) (P : Pairs l m)
    (sorted : ∀ i j, i ≤ j → j < m → nu S (l j) ≤ nu S (l i)) :
    Envelope (fun i => nu S (l i)) := by
  have unit := Arc175.unit rough
  have hm := (Orbit171.enumeration (m:=m) rough l P.nz P.complete P.unique).1
  have pos : 0 < #S := by have := NeZero.pos N;omega
  refine ⟨?_,?_,?_,?_⟩
  · intro i _
    refine ⟨div_nonneg (norm_nonneg _) (Nat.cast_nonneg _), (Arc175.nu_le S pos _).trans ?_⟩
    rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  · exact fun i hi => sorted i (i+1) (by omega) (by omega)
  · exact (sum_le_sum_of_subset_of_nonneg (range_mono hm)
      (fun i _ _ => by positivity)).trans (Poll174.budget unit l P S rough dense small)
  · intro i j h x y hx hy
    obtain ⟨a,b,ha,hb,hab⟩ := Arc175.bridge S pos l P sorted rough hm
      (i+1) (j+1) (by omega) (by omega) (by omega)
    rw [show i+1+(j+1)-1 = i+j+1 by omega] at hab
    exact (add_le_add (mul_le_mul_of_nonneg_left ha (by positivity : 0 ≤ 2*x))
      (mul_le_mul_of_nonneg_left hb (by positivity : 0 ≤ 2*y))).trans
        ((signal S pos a b x y hx hy).trans
          (add_le_add le_rfl (mul_le_mul_of_nonneg_left hab (by positivity))))

theorem orderMask (S : Finset G) :
    ∃ (m : ℕ) (l : ℕ → G), Pairs l m ∧
      ∀ i j, i ≤ j → j < m → nu S (l j) ≤ nu S (l i) := by
  obtain ⟨t,r,P,h⟩ := Connect174.ordered (mask S)
  exact ⟨t,r,P,fun i j a b => div_le_div_of_nonneg_right (h i j a b) (Nat.cast_nonneg _)⟩

#print axioms actual
#print axioms orderMask
end
end Queens.Signal175
