import Queens.Bounds.Short183.Cover
namespace Queens.Short183
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem restricted (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) :
    ∀ X : Finset G, ∃ a ∈ insert 0 X, ∃ b ∈ insert 0 X, ∃ c ∈ insert 0 X,
      ∀ d ∈ X, 682/1000 < nu S d → Covered a b c d := by
  intro X
  by_contra! fail
  have z : (0:G) ∈ insert 0 X := mem_insert_self _ _
  obtain ⟨a,ma,ha,na⟩ := fail 0 z 0 z 0 z
  have ia : a ∈ insert (0:G) X := mem_insert_of_mem ma
  obtain ⟨b,mb,hb,nb⟩ := fail a ia 0 z 0 z
  have ib : b ∈ insert (0:G) X := mem_insert_of_mem mb
  obtain ⟨c,mc,hc,nc⟩ := fail a ia b ib 0 z
  obtain ⟨d,_,hd,nd⟩ := fail a ia b ib c (mem_insert_of_mem mc)
  obtain ⟨⟨i,j,k,l⟩,nz,sz,h⟩ := relation rough S dense a b c d ha.le hb.le hc.le hd.le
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

def choices : Finset Vec :=
  let D := Icc (-4:ℤ) 4
  (D ×ˢ D ×ˢ D ×ˢ D).filter (fun v => v.2.2.2 ≠ 0 ∧ size v ≤ 4)

omit [NeZero N] in
theorem cap (rough : 10000 < N.minFac) (X : Finset G) (a b c : G)
    (cov : ∀ d ∈ X, Covered a b c d) : #X ≤ #choices := by
  classical
  unfold Covered at cov
  choose! v hv hs he using cov
  apply card_le_card_of_injOn v
  · intro d hd
    have small := hs d hd
    change v d ∈ choices
    simp only [choices,mem_filter,mem_product,mem_Icc]
    refine ⟨?_,hv d hd,small⟩
    unfold size at small
    omega
  · intro d hd e he' eq
    exact unique rough a b c d e (v d) (hv d hd) (hs d hd) (he d hd) (by rw [eq];exact he e he')

/-- All active subsets for all admissible masks on one given list. The
coefficient set is fixed independently of N, the list and the masks. -/
theorem cubic (rough : 10000 < N.minFac) (X : Finset G) :
    ∃ F : Finset (Finset G), #F ≤ (#X+1)^3 * 2^(#choices) ∧
      ∀ S : Finset G, 560684*N ≤ 5000001*#S →
        ∃ A ∈ F, ∀ d : G, d ∈ A ↔ d ∈ X ∧ 682/1000 < nu S d := by
  classical
  let B := insert 0 X
  let T := B ×ˢ B ×ˢ B
  let C := fun p : G × G × G => X.filter (Covered p.1 p.2.1 p.2.2)
  refine ⟨T.biUnion (fun p => (C p).powerset),?_,?_⟩
  · calc
      _ ≤ ∑ p ∈ T, #((C p).powerset) := card_biUnion_le
      _ ≤ ∑ _p ∈ T, 2^(#choices) := by
        refine sum_le_sum (fun p _ => ?_)
        rw [card_powerset]
        apply Nat.pow_le_pow_right (by decide)
        exact cap rough (C p) p.1 p.2.1 p.2.2 (fun _ h => (mem_filter.mp h).2)
      _ = (#B)^3 * 2^(#choices) := by
        rw [sum_const,smul_eq_mul]
        simp only [T,card_product]
        ring
      _ ≤ _ := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left (card_insert_le _ _) 3)
  intro S dense
  obtain ⟨a,ha,b,hb,c,hc,cov⟩ := restricted rough S dense X
  refine ⟨X.filter (fun d => 682/1000 < nu S d),?_,fun d => mem_filter⟩
  refine mem_biUnion.mpr ⟨(a,b,c),mem_product.mpr ⟨ha,mem_product.mpr ⟨hb,hc⟩⟩,
    mem_powerset.mpr ?_⟩
  intro d hd
  obtain ⟨hx,high⟩ := mem_filter.mp hd
  exact mem_filter.mpr ⟨hx,cov d hx high⟩

#print axioms cap
#print axioms cubic
end
end Queens.Short183
