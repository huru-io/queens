import Queens.Bounds.Mask173.Transform
import Mathlib.Combinatorics.Additive.CauchyDavenport

namespace Queens.Arc175
open Finset Mask173 ZMod
open scoped Pointwise
noncomputable section

variable {N m : ℕ} [NeZero N]
local notation "G" => ZMod N

omit [NeZero N] in
theorem unit (rough : 1000 < N.minFac) : IsUnit (2:G) := by
  have e : IsUnit ((2:ℕ):G) := by
    rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
    have hp := Nat.gcd_pos_of_pos_left N (show 0 < 2 by decide)
    have hl := Nat.gcd_le_left N (show 0 < 2 by decide)
    by_contra ne
    have := Nat.minFac_le_of_dvd (show 2 ≤ Nat.gcd 2 N by omega) (Nat.gcd_dvd_right 2 N)
    omega
  simpa using e

theorem nu_le (S : Finset G) (hS : 0 < S.card) (a : G) : nu S a ≤ nu S 0 := by
  have h : 0 < (#S:ℝ) := by exact_mod_cast hS
  rw [nu,nu,maskZero,Complex.norm_natCast,div_self h.ne',div_le_iff₀ h,one_mul]
  rw [coeff,dft_apply]
  refine (norm_sum_le _ _).trans ?_
  have pt (x : G) : ‖stdAddChar (-(x*a)) • ((mask S x:ℝ):ℂ)‖ =
        if x ∈ S then (1:ℝ) else 0 := by
    simp [mask,smul_eq_mul,stdAddChar_apply]; split <;> norm_num
  simp_rw [pt]
  simp

def block (l : ℕ → G) (k : ℕ) : Finset G :=
  insert 0 ((range k).image l ∪ (range k).image (fun x => -l x))

omit [NeZero N] in
theorem card (l : ℕ → G) (P : Pairs l m) (u : IsUnit (2:G)) (k : ℕ) (hk : k ≤ m) :
    #(block l k) = 2*k+1 := by
  let r := fun i => -l i
  have im : range k ⊆ range m := range_mono hk
  have zero : (0:G) ∉ (range k).image l ∪ (range k).image r := by
    intro bad
    rcases mem_union.mp bad with e|e
    · obtain ⟨i,hi,e⟩ := mem_image.mp e
      exact P.nz i (im hi) e
    · obtain ⟨i,hi,e⟩ := mem_image.mp e
      exact neg_ne_zero.mpr (P.nz i (im hi)) e
  have dis : Disjoint ((range k).image l) ((range k).image r) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,e⟩ := mem_image.mp hb
    have ij := P.unique i (im hi) j (im hj) (Or.inr e.symm)
    subst j
    apply P.nz i (im hi)
    apply u.mul_right_inj.mp
    rw [mul_zero,two_mul]
    exact eq_neg_iff_add_eq_zero.mp e.symm
  have inj : Set.InjOn l ↑(range k) := fun i hi j hj e => P.unique i (im hi) j (im hj) (Or.inl e)
  have inj' : Set.InjOn r ↑(range k) := fun i hi j hj e => inj hi hj (neg_inj.mp e)
  change #(insert 0 ((range k).image l ∪ (range k).image r)) = _
  rw [card_insert_of_notMem zero,card_union_of_disjoint dis,card_image_of_injOn inj,
      card_image_of_injOn inj',card_range,two_mul]

theorem bridge (S : Finset G) (hS : 0 < S.card) (l : ℕ → G) (P : Pairs l m)
    (sorted : ∀ i j, i ≤ j → j < m → nu S (l j) ≤ nu S (l i))
    (rough : 1000 < N.minFac) (hm : 10 ≤ m) (i j : ℕ) (hi : 0 < i)
    (hj : 0 < j) (sum : i+j ≤ 10) :
    ∃ a b : G, nu S (l (i-1)) ≤ nu S a ∧ nu S (l (j-1)) ≤ nu S b ∧
      nu S (a+b) ≤ nu S (l (i+j-1)) := by
  have sym (a : G) : nu S (-a) = nu S a := by
    simp only [nu,Mask173.reflect,Complex.norm_conj]
  have low (k : ℕ) (hk : k ≤ m) (a : G) (ha : a ∈ block l k) :
      nu S (l (k-1)) ≤ nu S a := by
    rcases mem_insert.mp ha with rfl|e
    · exact nu_le S hS _
    rcases mem_union.mp e with e|e
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp e
      have := mem_range.mp hz
      exact sorted _ _ (by omega) (by omega)
    · obtain ⟨z,hz,rfl⟩ := mem_image.mp e
      have := mem_range.mp hz
      rw [sym]
      exact sorted _ _ (by omega) (by omega)
  have ne (k : ℕ) : (block l k).Nonempty := ⟨0,mem_insert_self _ _⟩
  have grow := cauchy_davenport_minOrder_add (ne i) (ne j)
  have hN : N ≠ 1 := by intro e;rw [e] at rough;norm_num at rough
  simp only [ZMod.minOrder (NeZero.ne N) hN,min_le_iff,Nat.cast_le] at grow
  rw [card l P (unit rough) i (by omega),card l P (unit rough) j (by omega)] at grow
  have out : ¬ block l i + block l j ⊆ block l (i+j-1) := by
    intro sub
    have c := card_le_card sub
    rw [card l P (unit rough) _ (by omega)] at c
    omega
  obtain ⟨x,hx,miss⟩ := not_subset.mp out
  obtain ⟨a,ha,b,hb,rfl⟩ := mem_add.mp hx
  refine ⟨a,b,low i (by omega) a ha,low j (by omega) b hb,?_⟩
  have e : a+b ≠ 0 := fun z => miss (mem_insert.mpr (Or.inl z))
  obtain ⟨z,hz,el⟩ := P.complete _ e
  have le : i+j-1 ≤ z := by
    by_contra! small
    apply miss
    apply mem_insert.mpr
    right
    apply mem_union.mpr
    rcases el with u|u
    · exact Or.inl (mem_image.mpr ⟨z,mem_range.mpr small,u⟩)
    · exact Or.inr (mem_image.mpr ⟨z,mem_range.mpr small,by simp [u]⟩)
  have h := sorted _ _ le (mem_range.mp hz)
  rcases el with u|u
  · rwa [u] at h
  · rwa [u,sym] at h

#print axioms nu_le
#print axioms card
#print axioms bridge
end
end Queens.Arc175
