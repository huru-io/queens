import Queens.Bounds.Connect192.Graph
namespace Queens.FourMass198
open Finset Mask173
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def orbit (g : G) : Finset G := {g,2*g,3*g,4*g,-g,-(2*g),-(3*g),-(4*g)}
def menu (N : ℕ) [NeZero N] : Finset (Finset (ZMod N)) :=
  (univ.erase (0 : ZMod N)).image orbit

omit [NeZero N] in
theorem reflected (g : G) : orbit (-g) = orbit g := by
  ext z
  simp only [orbit,mem_insert,mem_singleton,mul_neg,neg_neg]
  tauto

omit [NeZero N] in
private theorem coeff (g x : G) (h : x ∈ orbit g) :
    ∃ k : ℤ, -4 ≤ k ∧ k ≤ 4 ∧ k ≠ 0 ∧ x = (k:G)*g := by
  simp only [orbit,mem_insert,mem_singleton] at h
  rcases h with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · exact ⟨1,by norm_num⟩
  · exact ⟨2,by norm_num⟩
  · exact ⟨3,by norm_num⟩
  · exact ⟨4,by norm_num⟩
  · exact ⟨-1,by norm_num⟩
  · exact ⟨-2,by norm_num⟩
  · exact ⟨-3,by norm_num⟩
  · exact ⟨-4,by norm_num⟩

omit [NeZero N] in
theorem generators (rough : 10000 < N.minFac) (g h : G) (nz : g ≠ 0) :
    orbit g = orbit h ↔ h = g ∨ h = -g := by
  refine ⟨fun e => ?_,by rintro (rfl|rfl); exact rfl;exact (reflected _).symm⟩
  obtain ⟨k,hk,uk,nk,ek⟩ := coeff g h (by rw [e]; simp [orbit])
  obtain ⟨j,hj,uj,_,ej⟩ := coeff g (4*h) (by rw [e]; simp [orbit])
  have rel : 4*k-j = 0 := by
    by_contra ne
    have unit := Reduce186.coeff_unit rough _ ne (by omega)
    apply nz
    apply unit.mul_right_inj.mp
    rw [mul_zero,Int.cast_sub,Int.cast_mul,Int.cast_ofNat,sub_mul,mul_assoc,← ek,ej,sub_self]
  rcases (show k=1 ∨ k= -1 by omega) with rfl|rfl
  · left;simpa using ek
  · right;simpa using ek

theorem exact_size (rough : 10000 < N.minFac) : #(menu N) = (N-1)/2 := by
  obtain ⟨m,l,P,_⟩ := Signal175.orderMask (∅ : Finset G)
  have count := pairSum (Arc175.unit (by omega)) l P (fun _ => 1) (fun _ => rfl)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range,card_erase_of_mem (mem_univ _),
    card_univ,ZMod.card] at count
  have eq : N-1 = 2*m := by exact_mod_cast count
  have cov : menu N = (range m).image (fun i => orbit (l i)) := by
    ext X
    simp only [menu,mem_image,mem_erase,mem_univ,and_true]
    constructor
    · rintro ⟨x,hx,rfl⟩
      obtain ⟨i,hi,e⟩ := P.complete x hx
      exact ⟨i,hi,((generators rough x _ hx).mpr e).symm⟩
    · rintro ⟨i,hi,rfl⟩
      exact ⟨l i,P.nz _ hi,rfl⟩
  have inj : Set.InjOn (fun i => orbit (l i)) ↑(range m) := by
    intro i hi j hj e
    exact P.unique i hi j hj ((generators rough _ _ (P.nz _ hj)).mp e.symm)
  rw [cov,card_image_of_injOn inj,card_range]
  omega

theorem linear (rough : 10000 < N.minFac) : #(menu N) ≤ (N-1)/2 :=
  (exact_size rough).le

#print axioms reflected
#print axioms generators
#print axioms exact_size
#print axioms linear
end Queens.FourMass198
