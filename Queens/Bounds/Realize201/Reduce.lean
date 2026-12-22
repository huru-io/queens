import Queens.Bounds.FourMass198.Final

namespace Queens.Realize201
open Finset Mask173 Connect192 FourMass198
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def four (S : Finset G) (a : G) :=
  nu S a + nu S (2*a) + nu S (3*a) + nu S (4*a)

omit [NeZero N] in
theorem orbit_size (rough : 10000 < N.minFac) (a : G) (nz : a ≠ 0) :
    #(orbit a) = 8 ∧ 0 ∉ orbit a := by
  let L : List ℤ := [1,2,3,4,-1,-2,-3,-4]
  let f := fun z : ℤ => (z:G)*a
  have b : ∀ i ∈ L, -4 ≤ i ∧ i ≤ 4 ∧ i ≠ 0 := by decide
  have inj : ∀ i ∈ L, ∀ j ∈ L, f i = f j → i = j := by
    intro i hi j hj eq
    have := b i hi
    have bj := b j hj
    by_contra ne
    have u := Reduce186.coeff_unit rough (i-j) (by omega) (by omega)
    apply nz
    exact u.mul_right_inj.mp (by rw [Int.cast_sub,sub_mul,mul_zero];exact sub_eq_zero.mpr eq)
  have nd := List.Nodup.map_on inj (by decide : L.Nodup)
  have e : (L.map f).toFinset = orbit a := by norm_num [L,f,orbit]
  rw [← e,List.toFinset_card_of_nodup nd,List.length_map]
  refine ⟨rfl,?_⟩
  intro h
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp (List.mem_toFinset.mp h)
  have h' := b i hi
  have u := Reduce186.coeff_unit rough i h'.2.2 (by omega)
  exact nz (u.mul_right_inj.mp (by rw [mul_zero];exact eq))

theorem orbit_sum (rough : 10000 < N.minFac) (S : Finset G) (a : G) (nz : a ≠ 0) :
    ∑ x ∈ orbit a, (nu S x - 682/1000) = 2*(four S a - 2728/1000) := by
  let L : List G := [a,2*a,3*a,4*a,-a,-(2*a),-(3*a),-(4*a)]
  have identify : L.toFinset = orbit a := by simp [L,orbit]
  have nd (l : List G) (e : #l.toFinset = l.length) : l.Nodup := by
    induction l with
    | nil => simp
    | cons v l ih =>
      rw [List.toFinset_cons,List.length_cons] at e
      have h := List.toFinset_card_le (l:=l)
      have n : v ∉ l.toFinset := by
        intro k
        rw [card_insert_of_mem k] at e
        omega
      rw [card_insert_of_notMem n] at e
      exact List.nodup_cons.mpr ⟨by simpa using n,ih (by omega)⟩
  have ls (f : G → ℝ) (l : List G) (h : l.Nodup) :
      ∑ x ∈ l.toFinset, f x = (l.map f).sum := by
    induction l with
    | nil => simp
    | cons v l ih =>
      obtain ⟨n,h⟩ := List.nodup_cons.mp h
      rw [List.toFinset_cons,sum_insert (by simpa using n),ih h]
      simp
  rw [← identify,ls _ L (nd L (by rw [identify,(orbit_size rough a nz).1]; rfl))]
  simp only [L,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,Connect192.sym,four]
  ring

theorem below (rough : 10000 < N.minFac) (S : Finset G) (a : G) (nz : a ≠ 0) :
    2*(four S a - 2728/1000) ≤ excess S := by
  rw [← orbit_sum rough S a nz,excess]
  let A := orbit a ∩ active S
  calc
    _ ≤ ∑ x ∈ A, (nu S x - 682/1000) := by
      apply sum_le_sum_of_subset_of_nonpos inter_subset_left
      intro x hx no
      have n : x ≠ 0 := fun h => (orbit_size rough a nz).2 (h ▸ hx)
      have nt : x ∉ active S := fun h => no (mem_inter.mpr ⟨hx,h⟩)
      exact sub_nonpos.mpr (le_of_not_gt fun h => nt ((Connect192.mem S x).mpr ⟨n,h⟩))
    _ ≤ _ := sum_le_sum_of_subset_of_nonneg inter_subset_right
      (fun x hx _ => sub_nonneg.mpr ((Connect192.mem S x).mp hx).2.le)

/-- At and above the cutoff, the four-term score decides every threshold comparison. -/
theorem threshold (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (z : ℝ) (cut : 694/1000 ≤ z) :
    2*z ≤ excess S ↔ ∃ a : G, a ≠ 0 ∧ z+2728/1000 ≤ four S a := by
  constructor
  · intro h
    obtain ⟨_,_,g,nz,eq,_,value⟩ := rigidity rough S dense small (by linarith only [cut,h])
    exact ⟨g,nz,by unfold four;linarith only [h,value]⟩
  · rintro ⟨a,nz,h⟩
    linarith only [h,below rough S a nz]

#print axioms orbit_size
#print axioms orbit_sum
#print axioms below
#print axioms threshold
end
end Queens.Realize201
