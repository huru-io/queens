import Queens.Bounds.Six192.Final

namespace Queens.Double195
open Finset Connect192
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/- Start by deriving a second sign pair from the first. Compared with
Connect192.build, the strengthened invariant is 4*k ≤ #X throughout. -/
omit [NeZero N] in
theorem grow_doubled (A : Finset G) (u : IsUnit (2:G)) (v : IsUnit (3:G))
    (zero : 0 ∉ A) (cl : Closed A) (conn : Connected A)
    (dbl : ∃ a ∈ A, a+a ∈ A) : ∃ k, Built A k ∧ 4*k ≤ #A := by
  classical
  let Good := fun X : Finset G => X.Nonempty ∧ Closed X ∧ ∃ k, Built X k ∧ 4*k ≤ #X
  let L := A.powerset.filter Good
  have start : L.Nonempty := by
    obtain ⟨a,ha,h2⟩ := dbl
    obtain ⟨sub,cx,n⟩ := grow A ∅ u zero cl (empty_subset _) (by simp [Closed]) a ha (by simp)
    have na : a ≠ 0 := fun e => zero (e ▸ ha)
    have out : a+a ∉ extend ∅ a := by
      simp only [extend,mem_insert,notMem_empty,or_false]
      rintro (eq|eq)
      · exact na (add_eq_right.mp eq)
      · apply na
        apply v.mul_right_inj.mp
        rw [mul_zero, show (3:G)*a = a+a+a by ring]
        exact eq_neg_iff_add_eq_zero.mp eq
    obtain ⟨sub2,c2,n2⟩ := grow A _ u zero cl sub cx _ h2 out
    have h : Built (extend (extend ∅ a) (a+a)) 1 :=
      .derive (.seed a) (-a) (a+a) (by simp [extend]) out
        (Or.inl (by rw [neg_add_cancel_left];exact mem_insert_self _ _))
    exact ⟨_,mem_filter.mpr ⟨mem_powerset.mpr sub2,⟨_,mem_insert_self _ _⟩,c2,1,h,
      by rw [n2,n,card_empty]⟩⟩
  obtain ⟨X,hX,top⟩ := exists_max_image L card start
  obtain ⟨small,nx,cx,k,hk,bound⟩ := mem_filter.mp hX
  have sub := mem_powerset.mp small
  by_cases eq : X = A
  · subst X;exact ⟨k,hk,bound⟩
  let Y := A \ X
  have ny : Y.Nonempty := sdiff_nonempty.mpr (fun h => eq (Subset.antisymm sub h))
  have cy : Closed Y := by
    intro z hz
    obtain ⟨ha,hx⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨cl _ ha,fun h => hx (by simpa using cx _ h)⟩
  obtain ⟨a,ha,b,hb,ab⟩ := conn X Y (union_sdiff_of_subset sub) disjoint_sdiff_self_right cx cy nx ny
  obtain ⟨inside,out⟩ := mem_sdiff.mp hb
  obtain ⟨sub1,c1,n1⟩ := grow A X u zero cl sub cx b inside out
  exfalso
  by_cases old : a+b ∈ extend X b
  · have rule : a+b ∈ X ∨ a+b = -b := by
      simp only [extend,mem_insert] at old
      rcases old with h|h|h
      · exact (zero ((add_eq_right.mp h) ▸ sub ha)).elim
      · exact Or.inr h
      · exact Or.inl h
    have max1 := top (extend X b) (mem_filter.mpr ⟨mem_powerset.mpr sub1,⟨_,mem_insert_self _ _⟩,c1,
      k,.derive hk a b ha out rule,by omega⟩)
    omega
  obtain ⟨sub2,c2,n2⟩ := grow A _ u zero cl sub1 c1 (a+b) ab old
  have max2 := top (extend (extend X b) (a+b)) (mem_filter.mpr ⟨mem_powerset.mpr sub2,
    ⟨_,mem_insert_self _ _⟩,c2,k+1,.branch hk a b ha out old,by omega⟩)
  omega

theorem grow_two (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) (five : #(active S) = 10)
    (dbl : ∃ a ∈ active S, a+a ∈ active S) :
    ∃ k ≤ 2, Built (active S) k := by
  have nz : (0:G) ∉ active S := by simp [Connect192.mem]
  have cl : Closed (active S) := by
    intro x hx
    rw [Connect192.mem,Connect192.sym,neg_ne_zero]
    exact (Connect192.mem S x).mp hx
  have v : IsUnit (3:G) := by
    simpa using Reduce186.coeff_unit rough (3:ℤ) (by decide) (by decide)
  obtain ⟨k,h,b⟩ := grow_doubled _ (Arc175.unit (by omega)) v nz cl
    (connected rough S dense small high) dbl
  exact ⟨k,by omega,h⟩

#print axioms grow_doubled
#print axioms grow_two
end
end Queens.Double195
