import Queens.Bounds.FourMass198.Bound
import Queens.Bounds.FourMass198.Expand
import Queens.Bounds.FourMass198.Slots
import Queens.Bounds.FourArc198.Four
import Queens.Bounds.Score198.Final

namespace Queens.FourMass198
open Finset Mask173 Connect192 Score198
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem four_slots (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N) (high : 1388/1000 ≤ excess S) :
    ∃ a : G, a ≠ 0 ∧ 3422/1000 ≤ nu S a + nu S (2*a) + nu S (3*a) + nu S (4*a) ∧
      ∀ x : G, x ∈ active S ↔
        (x=a ∨ x = -a) ∨ (x=2*a ∨ x = -(2*a)) ∨ (x=3*a ∨ x = -(3*a)) ∨ (x=4*a ∨ x = -(4*a)) := by
  obtain ⟨n,_⟩ := Score198.four rough S dense small high
  obtain ⟨t,u,inv,a,b,c,d,ha,ab,bc,cd,hd,big,exactA⟩ := ordered rough S high n
  have q := cost (profile S dense t u inv) a b c d ha ab bc cd hd big
  rw [expand a b c d ha ab bc cd] at q
  obtain ⟨hb,hc,last⟩ := count a b c d ha ab bc cd q
  let g := u*(a:G)
  have nz : g ≠ 0 := by
    intro e
    have z := congrArg (fun v : G => t*v) e
    change t*(u*(a:G)) = t*0 at z
    rw [← mul_assoc,inv,one_mul,mul_zero] at z
    have v := congrArg ZMod.val z
    rw [ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a < N),ZMod.val_zero] at v
    omega
  have mul (k : ℕ) : u*((↑(k*a)):G) = k*g := by unfold g; push_cast; ring
  have m2 := mul 2
  have m3 := mul 3
  have m4 := mul 4
  have m5 := mul 5
  norm_num only [Nat.cast_ofNat] at m2 m3 m4 m5
  rw [hb,hc] at big
  unfold signal at big
  rw [m2,m3] at big
  have last4 : d = 4*a := by
    rcases last with h|h
    · exact h
    · rw [h,m5] at big
      exact False.elim ((not_lt_of_ge big) (FourArc198.four S rough dense small g nz))
  rw [last4,m4] at big
  refine ⟨g,nz,big,?_⟩
  intro x
  rw [exactA,hb,hc,last4]
  simp only [exists_mem_insert,mem_singleton,exists_eq_left,m2,m3,m4]
  <;> rfl

#print axioms four_slots
end
end Queens.FourMass198
