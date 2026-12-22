import Queens.Bounds.Shift169.Margin
import Queens.Bounds.Shift169.Pad
import Queens.Bounds.Real168.Plan
import Queens.Bounds.Series168.Sequence

namespace Queens.Shift169
open Audit168 Series168 Filter
open scoped Classical

theorem above_plan : Audit159.Fractional (111228/1000000) := by
  obtain ⟨L,par⟩ := padding
  refine ⟨1/20000000,5000002,L,by norm_num,by norm_num,?_⟩
  intro b hn hr
  obtain ⟨hn0,h,lo,hi,rough,odd⟩ := par b.n hn
  have rate : 1000000*b.pins.length ≤ 111228*b.n := by
    exact_mod_cast (show 1000000*(b.pins.length:ℝ) ≤ 111228*b.n by linarith)
  obtain ⟨R,bal,allowed,axes⟩ := retain (valid b) h
  have hm : 0 < b.m := by unfold Audit159.Input.m; omega
  have slack : (1/20000000 : ℝ) * ((b.n:ℝ)-b.pins.length+h) ≤ h := by
    have l : (b.n:ℝ) ≤ 10000000*h := by exact_mod_cast lo
    linarith [Nat.cast_nonneg (α:=ℝ) b.pins.length, Nat.cast_nonneg (α:=ℝ) h]
  have gap := coercive odd bal rough rate hi
  obtain ⟨y,eq,price⟩ := Inverse168.response odd bal (by omega) (by omega) gap
  exact Real168.plan (b:=b) bal allowed axes hm _ slack y eq price

/-- 11.1228% of the side, including equality, for sufficiently large ordinary boards. -/
theorem above_ninth :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C →
      1000000 * C.length ≤ 111228 * n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c := by
  obtain ⟨N,h⟩ := Audit159.ordinary _ (by norm_num) above_plan
  refine ⟨N,?_⟩
  intro n C ok rate hn
  have hr : 1000000 * (C.length:ℝ) ≤ 111228 * n := by exact_mod_cast rate
  exact h n C ok (by linarith) hn

theorem sequence :
    ∀ᶠ n : ℕ in atTop, (111228*n)/1000000 ≤ a n ∧ n/9 ≤ a n := by
  obtain ⟨M,all⟩ := above_ninth
  refine eventually_atTop.mpr ⟨M,fun n hn => ?_⟩
  have h : (111228*n)/1000000 ≤ a n := by
    apply Nat.le_findGreatest (by omega)
    intro C v nd len
    obtain ⟨f,ok,_⟩ := all n C ((same_input n C).mpr ⟨v,nd⟩) (by omega) hn
    exact ⟨f,ok⟩
  exact ⟨h,by omega⟩

theorem strict_improvement : (1111112:ℝ)/10000000 < 111228/1000000 := by norm_num

theorem lower_limit : (111228:ℝ)/1000000 ≤ liminf ratio atTop := by
  have lo : ∀ᶠ n : ℕ in atTop, 0 ≤ ratio n :=
    Eventually.of_forall fun n => by unfold ratio; positivity
  have hi : ∀ᶠ n : ℕ in atTop, ratio n ≤ 1 := by
    refine eventually_atTop.mpr ⟨1,fun n hn => ?_⟩
    have np : 0 < (n:ℝ) := by exact_mod_cast show 0 < n by omega
    rw [ratio,div_le_iff₀ np,one_mul]
    exact_mod_cast bound n
  apply (le_liminf_iff' (isBoundedUnder_of_eventually_le hi).isCoboundedUnder_ge
    (isBoundedUnder_of_eventually_ge lo)).mpr
  intro y hy
  by_cases neg : y ≤ 0
  · exact lo.mono fun _ h => neg.trans h
  let ρ : ℝ := 111228/1000000
  have ld : y < ρ := hy
  obtain ⟨M,hm⟩ := exists_nat_gt (1 / (ρ-y))
  obtain ⟨K,hk⟩ := above_ninth
  refine eventually_atTop.mpr ⟨max K M,fun n hn => ?_⟩
  have large := (div_lt_iff₀ (sub_pos.mpr ld)).mp
    (hm.trans_le (by exact_mod_cast (le_max_right K M).trans hn : (M:ℝ) ≤ n))
  have np : 0 < (n:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_pos.mpr ld).le]
  rw [ratio,le_div_iff₀ np]
  have fl := Nat.floor_le (show 0 ≤ ρ*n by unfold ρ; positivity)
  have len : ⌊ρ*n⌋₊ ≤ n := by
    have : (⌊ρ*n⌋₊:ℝ) ≤ n := fl.trans (mul_le_of_le_one_left np.le (by unfold ρ; norm_num))
    exact_mod_cast this
  have low : ⌊ρ*n⌋₊ ≤ a n := by
    apply Nat.le_findGreatest len
    intro C v nd le
    have r : (C.length:ℝ) ≤ ρ*n := (by exact_mod_cast le : (C.length:ℝ) ≤ ⌊ρ*n⌋₊).trans fl
    have t : 1000000 * C.length ≤ 111228 * n := by
      unfold ρ at r
      exact_mod_cast (show 1000000*(C.length:ℝ) ≤ 111228*n by linarith)
    obtain ⟨f,ok,_⟩ := hk n C ((same_input n C).mpr ⟨v,nd⟩) t ((le_max_left K M).trans hn)
    exact ⟨f,ok⟩
  have lb : (⌊ρ*n⌋₊:ℝ) ≤ a n := by exact_mod_cast low
  linarith [Nat.lt_floor_add_one (ρ*n)]

#print axioms lower_limit
#print axioms above_plan
#print axioms above_ninth
#print axioms sequence
#print axioms strict_improvement
end Queens.Shift169
