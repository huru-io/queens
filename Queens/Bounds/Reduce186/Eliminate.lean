import Queens.Bounds.Short183.Triple
import Queens.Bounds.Short183.Count

namespace Queens.Reduce186
open Short183
variable {N : ℕ}
local notation "G" => ZMod N

/-- A witness to independence over the rationals. -/
def Indep (r s : Vec) : Prop :=
  ∀ u v : ℤ, u ≠ 0 → v ≠ 0 → u • r ≠ v • s

def Rel (a b c : G) : Prop :=
  ∃ v : Vec, v.2.2.2 = 0 ∧ v ≠ 0 ∧ size v ≤ 34 ∧ val a b c 0 v = 0

private theorem simple (a b c d : G) (v : Vec) (e : v.2.2.2 = 0)
    (nz : v ≠ 0) (sm : size v ≤ 34) (hv : val a b c d v = 0) : Rel a b c :=
  ⟨v,e,nz,sm,by simpa [val,e] using hv⟩

private theorem det (i j k l : ℤ) :
    (i*j-k*l).natAbs ≤ i.natAbs*j.natAbs+k.natAbs*l.natAbs := by
  simpa [sub_eq_add_neg,Int.natAbs_mul] using Int.natAbs_add_le (i*j) (-(k*l))

theorem coeff_unit (rough : 10000 < N.minFac) (l : ℤ)
    (nz : l ≠ 0) (small : l.natAbs ≤ 1000) : IsUnit (l:G) := by
  have u := Orbit171.small_unit (N:=N) (by omega) (Int.natAbs_pos.mpr nz) small
  rw [← Int.cast_natCast,Int.natCast_natAbs] at u
  rcases le_total 0 l with h|h
  · rwa [abs_of_nonneg h] at u
  · rw [abs_of_nonpos h,Int.cast_neg] at u
    simpa using u.neg

private theorem lastSmall (rough : 10000 < N.minFac) (a b c d : G) (hd : d ≠ 0)
    (v : Vec) (nz : v.2.2.2 ≠ 0) (h : size v ≤ 12) (e : val a b c d v = 0) :
    v.2.2.2.natAbs < size v := by
  by_contra! full
  unfold size at full h
  have l := coeff_unit rough v.2.2.2 nz (by omega)
  have ei : v.1 = 0 := by omega
  have ej : v.2.1 = 0 := by omega
  have ek : v.2.2.1 = 0 := by omega
  simp [val,ei,ej,ek] at e
  apply hd
  apply l.mul_right_inj.mp
  rw [mul_zero]
  exact e

private theorem length (r s : Vec) (mr : r.2.2.2 ≠ 0) (ms : s.2.2.2 ≠ 0)
    (hr : size r ≤ 4) (hs : size s ≤ 12)
    (bm : r.2.2.2.natAbs < 4) (bk : s.2.2.2.natAbs < 12) :
    size (s.2.2.2 • r - r.2.2.2 • s) ≤ 34 := by
  let m := r.2.2.2.natAbs
  let k := s.2.2.2.natAbs
  have mp : 0 < m := Int.natAbs_pos.mpr mr
  have kp : 0 < k := Int.natAbs_pos.mpr ms
  have small : k*(r.1.natAbs+r.2.1.natAbs+r.2.2.1.natAbs)+
      m*(s.1.natAbs+s.2.1.natAbs+s.2.2.1.natAbs) ≤ 34 := by
    have a : r.1.natAbs+r.2.1.natAbs+r.2.2.1.natAbs + m ≤ 4 := hr
    have b : s.1.natAbs+s.2.1.natAbs+s.2.2.1.natAbs + k ≤ 12 := hs
    have upper : m ≤ 3 := by unfold m; omega
    have ku : k ≤ 11 := by unfold k;omega
    have v := Nat.mul_le_mul_left k a
    have u := Nat.mul_le_mul_left m b
    interval_cases m <;> simp only [Nat.mul_add,Nat.mul_one,Nat.one_mul] at * <;> omega
  simp only [size,Prod.fst_sub,Prod.snd_sub,Prod.smul_fst,Prod.smul_snd,
    smul_eq_mul,mul_comm s.2.2.2 r.2.2.2,sub_self,Int.natAbs_zero,add_zero]
  refine (add_le_add (add_le_add (det _ _ _ _) (det _ _ _ _)) (det _ _ _ _)).trans ?_
  unfold k m at small
  simp only [Nat.mul_add] at small
  omega

theorem eliminate (rough : 10000 < N.minFac) (a b c d : G) (hd : d ≠ 0) (r s : Vec)
    (nz : r ≠ 0) (nz' : s ≠ 0) (hr : size r ≤ 4) (hs : size s ≤ 12)
    (vr : val a b c d r = 0) (vs : val a b c d s = 0) (ind : Indep r s) :
    Rel a b c := by
  by_cases mr : r.2.2.2 = 0
  · exact simple a b c d r mr nz (by omega) vr
  by_cases ms : s.2.2.2 = 0
  · exact simple a b c d s ms nz' (by omega) vs
  apply simple a b c d (s.2.2.2 • r - r.2.2.2 • s) ?_ (sub_ne_zero.mpr (ind _ _ ms mr)) (length r s mr ms hr hs
    ((lastSmall rough a b c d hd r mr (by omega) vr).trans_le hr)
    ((lastSmall rough a b c d hd s ms hs vs).trans_le hs))
  · rw [show val a b c d (s.2.2.2 • r - r.2.2.2 • s) =
        (s.2.2.2:G)*val a b c d r - (r.2.2.2:G)*val a b c d s by
        simp [val];ring,vr,vs,mul_zero,mul_zero,sub_self]
  · simp [mul_comm]

#print axioms eliminate
end Queens.Reduce186
