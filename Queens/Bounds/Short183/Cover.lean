import Queens.Bounds.Short183.Four

namespace Queens.Short183
open Finset Mask173
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- The coefficient of d must be nonzero and has absolute value at most four. -/
def Covered (a b c d : G) : Prop :=
  ∃ v : Vec, v.2.2.2 ≠ 0 ∧ size v ≤ 4 ∧ val a b c d v = 0

/-- One triple suffices simultaneously for every frequency at or above the cap boundary. -/
theorem cover (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) :
    ∃ a b c : G, ∀ d : G, 682/1000 ≤ nu S d → Covered a b c d := by
  by_contra! fail
  obtain ⟨a,ha,na⟩ := fail 0 0 0
  obtain ⟨b,hb,nb⟩ := fail a 0 0
  obtain ⟨c,hc,nc⟩ := fail a b 0
  obtain ⟨d,hd,nd⟩ := fail a b c
  obtain ⟨⟨i,j,k,l⟩,nz,sz,h⟩ := relation rough S dense a b c d ha hb hc hd
  by_cases el : l ≠ 0
  · exact nd ⟨(i,j,k,l),el,sz,h⟩
  replace el := not_not.mp el
  subst l
  by_cases ek : k ≠ 0
  · exact nc ⟨(i,j,0,k),ek,by simpa [size] using sz,by simpa [val] using h⟩
  replace ek := not_not.mp ek
  subst k
  by_cases ej : j ≠ 0
  · exact nb ⟨(i,0,0,j),ej,by simpa [size] using sz,by simpa [val] using h⟩
  replace ej := not_not.mp ej
  subst j
  have ei : i ≠ 0 := by intro h;subst i;exact nz rfl
  exact na ⟨(0,0,0,i),ei,by simpa [size] using sz,by simpa [val] using h⟩

omit [NeZero N] in
/-- Each choice of coefficients yields at most one group element. -/
theorem unique (rough : 10000 < N.minFac) (a b c d e : G) (v : Vec)
    (nz : v.2.2.2 ≠ 0) (sz : size v ≤ 4)
    (hd : val a b c d v = 0) (he : val a b c e v = 0) : d=e := by
  have eq : (v.2.2.2:G)*d = (v.2.2.2:G)*e := add_left_cancel (hd.trans he.symm)
  have unit := Orbit171.small_unit (N:=N) (by omega) (Int.natAbs_pos.mpr nz)
    (by unfold size at sz;omega)
  apply unit.mul_right_inj.mp
  rcases le_total 0 v.2.2.2 with h|h
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonneg h]
    exact eq
  · rw [← Int.cast_natCast,Int.natCast_natAbs,abs_of_nonpos h,Int.cast_neg,neg_mul,neg_mul,eq]

#print axioms cover
#print axioms unique
end Queens.Short183
