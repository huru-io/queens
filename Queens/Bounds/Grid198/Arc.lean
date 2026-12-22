import Queens.Bounds.Layer186.Energy
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.Data.Int.Interval

namespace Queens.Grid198
open Finset Layer186
open scoped Real
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem left_or_right (x : G) (r : ℝ) (hr : 0 ≤ r)
    (h : 1 - Real.cos (2*π*((x.val:ℝ)/N)) < 1 - Real.cos (2*π*r)) :
    (x.val:ℝ)/N ≤ r ∨ ((-x).val:ℝ)/N ≤ r := by
  by_cases hx : x = 0
  · left; simpa [hx] using hr
  have : NeZero x := ⟨hx⟩
  have hn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have q : ((-x).val:ℝ)/N = 1-(x.val:ℝ)/N := by
    rw [ZMod.val_neg_of_ne_zero,Nat.cast_sub (ZMod.val_lt x).le,sub_div,div_self hn.ne']
  by_contra! e
  have hp := Real.pi_pos
  by_cases t : (x.val:ℝ)/N ≤ 1/2
  · have y := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2*π*r by positivity)
      (show 2*π*((x.val:ℝ)/N) ≤ π by nlinarith)
      (show 2*π*r ≤ 2*π*((x.val:ℝ)/N) by exact mul_le_mul_of_nonneg_left e.1.le (by positivity))
    linarith
  · have y := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2*π*r by positivity)
      (show 2*π-2*π*((x.val:ℝ)/N) ≤ π by nlinarith)
      (show 2*π*r ≤ 2*π-2*π*((x.val:ℝ)/N) by
        have t1 := mul_le_mul_of_nonneg_left e.2.le (show 0 ≤ 2*π by positivity)
        rw [q] at t1
        linarith only [t1])
    rw [Real.cos_two_pi_sub] at y
    linarith

theorem fiber_inj (a x y : G) (eq : x*a = y*a)
    (same : x.val/addOrderOf a = y.val/addOrderOf a) :
    x = y := by
  have aux (b c : G) (e : b*a = c*a) (le : b.val ≤ c.val)
      (t : b.val/addOrderOf a = c.val/addOrderOf a) : b = c := by
    have h : addOrderOf a ∣ c.val-b.val := by
      rw [addOrderOf_dvd_iff_nsmul_eq_zero, nsmul_eq_mul,Nat.cast_sub le,sub_mul]
      simp only [ZMod.natCast_val,ZMod.cast_id,e,sub_self]
    have d : 0 < addOrderOf a := addOrderOf_pos a
    have sm : c.val-b.val < addOrderOf a := by
      have x1 := Nat.mod_add_div b.val (addOrderOf a)
      have x2 := Nat.mod_add_div c.val (addOrderOf a)
      rw [t] at x1
      have := Nat.mod_lt c.val d
      omega
    have : c.val-b.val = 0 := Nat.eq_zero_of_dvd_of_lt h sm
    exact ZMod.val_injective N (by omega)
  rcases le_total x.val y.val with le|le
  · exact aux x y eq le same
  · exact (aux y x eq.symm le same.symm).symm

theorem arc (rough : 10000 < N.minFac) (a : G) (ha : a ≠ 0) (r : ℝ)
    (hr : 0 ≤ r) (_hu : r ≤ 1/10) :
    (((univ.filter (fun x => 1 - Real.cos (phase a x) < 1 - Real.cos (2*π*r))).card:ℝ)/N)
      ≤ 2*r+1/10000 := by
  let g := Nat.gcd N a.val
  let d := addOrderOf a
  have gp : 0 < g := Nat.gcd_pos_of_pos_left a.val (NeZero.pos N)
  have dp : 0 < d := addOrderOf_pos a
  have dg : g*d=N := by
    have cast : (a.val:G) = a := by simp
    have ar : d=N/g := by
      have t := ZMod.addOrderOf_coe a.val (NeZero.ne N)
      rw [cast] at t
      exact t
    rw [ar]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have big : 10000 < d := by
    have d1 : d ≠ 1 := by
      intro h
      have t : d ∣ 1 := h ▸ dvd_refl _
      have s := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf a ∣ 1 from t)
      exact ha (by simpa using s)
    exact rough.trans_le (Nat.minFac_le_of_dvd (by omega : 2 ≤ d) ⟨g,by rw [mul_comm,dg]⟩)
  have nn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have gn : (0:ℝ) < g := by exact_mod_cast gp
  have dgn : (g:ℝ)*d=N := by exact_mod_cast dg
  let m := ⌊r*(d:ℝ)⌋₊
  have slot (x : G) (hx : ((x*a).val:ℝ)/N ≤ r) :
      ∃ k : ℕ, k ≤ m ∧ x*a = (g:G)*k := by
    have div : g ∣ (x*a).val := by
      rw [ZMod.val_mul,Nat.dvd_mod_iff (show g ∣ N from Nat.gcd_dvd_left _ _)]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    obtain ⟨k,hk⟩ := div
    refine ⟨k,Nat.le_floor ?_,?_⟩
    · rw [div_le_iff₀ nn,hk,Nat.cast_mul,← dgn] at hx
      exact (mul_le_mul_iff_right₀ gn).mp (by nlinarith only [hx])
    · rw [← Nat.cast_mul,← hk];simp
  let F := univ.filter (fun x => 1 - Real.cos (phase a x) < 1 - Real.cos (2*π*r))
  have rep : ∀ x ∈ F, ∃ k : ℤ, k ∈ Icc (-(m:ℤ)) m ∧ x*a = (g:G)*k := by
    intro x hx
    rcases left_or_right (x*a) r hr (mem_filter.mp hx).2 with h|h
    · obtain ⟨k,hk,e⟩ := slot x h
      exact ⟨k,mem_Icc.mpr (by omega),by simpa using e⟩
    · obtain ⟨k,hk,e⟩ := slot (-x) (by rw [neg_mul];exact h)
      refine ⟨-(k:ℤ),mem_Icc.mpr (by omega),?_⟩
      rw [neg_mul] at e
      rw [Int.cast_neg,Int.cast_natCast,mul_neg,← e,neg_neg]
  choose! k hk eq using rep
  have bound : #F ≤ #(Icc (-(m:ℤ)) (m:ℤ) ×ˢ range g) := by
    apply card_le_card_of_injOn (fun x => (k x,x.val/d))
    · intro x hx
      exact mem_product.mpr ⟨hk x hx,mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr
        (dg.symm ▸ ZMod.val_lt x))⟩
    · intro x hx y hy e
      obtain ⟨a1,a2⟩ := Prod.mk.inj e
      exact fiber_inj a x y (by rw [eq x hx,eq y hy,a1]) a2
  rw [card_product,Int.card_Icc,card_range] at bound
  have cnt : #F ≤ (2*m+1)*g := by
    have e : ((m:ℤ)+1 - -(m:ℤ)).toNat=2*m+1 := by omega
    rwa [e] at bound
  have rc : (#F:ℝ) ≤ (2*(m:ℝ)+1)*g := by exact_mod_cast cnt
  have mf : (m:ℝ) ≤ r*d := Nat.floor_le (by positivity)
  have bd : (10000:ℝ) ≤ d := by exact_mod_cast big.le
  rw [div_le_iff₀ nn,← dgn]
  exact rc.trans (by nlinarith only [mul_le_mul_of_nonneg_right mf gn.le,
    mul_le_mul_of_nonneg_right bd gn.le])

#print axioms left_or_right
#print axioms fiber_inj
#print axioms arc
end
end Queens.Grid198
