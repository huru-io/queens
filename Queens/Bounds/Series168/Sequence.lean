import Queens.Bounds.Audit168.Limit
import Queens.Bounds.Threshold25Bridge
import Queens.Bounds.ThresholdCut28
import Mathlib.Order.LiminfLimsup
import Mathlib.Data.Nat.Find

namespace Queens.Series168
open Filter Threshold25 Threshold25Bridge
open scoped Classical
noncomputable section

/-- Maximum guaranteed k in [0,n], default zero if even the empty board fails. -/
def a (n : ℕ) := Nat.findGreatest (Guaranteed n) n
def ratio (n : ℕ) : ℝ := (a n : ℝ) / n

theorem same_input (n : ℕ) (C : Clues) :
    Route100.Legal n C ↔ Residual.Valid n C ∧ (C.map Prod.fst).Nodup := by
  have e : Route100.Legal n C ↔ OrdinarySpec.Legal n C := OrdinarySpec.legal_iff.symm
  constructor
  · intro h
    have ok := e.mp h
    exact ⟨(OrdinarySpec.strict_iff.mp ok).1,ok.2.1⟩
  · rintro ⟨ok,nd⟩
    exact e.mpr (OrdinarySpec.strict_iff.mpr ⟨ok,List.Nodup.of_map Prod.fst nd⟩)

theorem bound (n : ℕ) : a n ≤ n := Nat.findGreatest_le n

theorem attained {n k : ℕ} (pos : 0 < k) :
    k ≤ a n ↔ k ≤ n ∧ Guaranteed n k := by
  constructor
  · intro h
    have hg : Guaranteed n (a n) :=
      Nat.findGreatest_of_ne_zero rfl (ne_of_gt (pos.trans_le h))
    exact ⟨h.trans (bound n),fun C v u c => hg C v u (c.trans h)⟩
  · rintro ⟨s,p⟩
    exact Nat.le_findGreatest s p

/-- The remaining obligation is EXACTLY the universal five-clue case. -/
theorem term_iff (n : ℕ) (lo : 25 ≤ n) (hi : n ≤ 28) :
    a n = 5 ↔ Exact n 5 := by
  have h : 5 ≤ a n ↔ Exact n 5 := by
    rw [attained (by decide), exact_iff (by omega)]
    exact and_iff_right (by omega)
  have up : a n ≤ 5 := by
    by_contra! bigger
    have g := ((attained (n:=n) (k:=6) (by decide)).mp (by omega)).2
    by_cases e : n = 28
    · subst n
      have := ThresholdCut.upper_bound28 g
      omega
    · have := Threshold25.upper_bound (by omega) g
      omega
  exact ⟨fun e => h.mp e.ge, fun v => le_antisymm up (h.mpr v)⟩

theorem eventual (ρ : ℝ) (r₀ : 0 ≤ ρ) (r₁ : ρ < 1/9) :
    ∀ᶠ n : ℕ in atTop, ⌊ρ*n⌋₊ ≤ a n := by
  obtain ⟨M,all⟩ := Audit168.below_ninth ρ r₀ r₁
  refine eventually_atTop.mpr ⟨M,fun n hn => ?_⟩
  have fl := Nat.floor_le (mul_nonneg r₀ (Nat.cast_nonneg (α:=ℝ) n))
  have side : ⌊ρ*n⌋₊ ≤ n := by
    have : (⌊ρ*n⌋₊:ℝ) ≤ n :=
      fl.trans (mul_le_of_le_one_left (by positivity) (by linarith))
    exact_mod_cast this
  apply Nat.le_findGreatest side
  intro C v nd len
  have rate : (C.length:ℝ) ≤ ρ*n := (by exact_mod_cast len : (C.length:ℝ) ≤ ⌊ρ*n⌋₊).trans fl
  obtain ⟨f,ok,_⟩ := all n C ((same_input n C).mpr ⟨v,nd⟩) rate hn
  exact ⟨f,ok⟩

/-- A bound on the lower limit, without assuming the sequence has a limit. -/
theorem lower_limit : (1:ℝ)/9 ≤ liminf ratio atTop := by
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
  obtain ⟨ρ,ld,rd⟩ := exists_between hy
  obtain ⟨M,hm⟩ := exists_nat_gt (1 / (ρ-y))
  obtain ⟨K,hk⟩ := eventually_atTop.mp (eventual ρ (by linarith) rd)
  refine eventually_atTop.mpr ⟨max K M,fun n hn => ?_⟩
  have large := (div_lt_iff₀ (sub_pos.mpr ld)).mp
    (hm.trans_le (by exact_mod_cast (le_max_right K M).trans hn : (M:ℝ) ≤ n))
  have np : 0 < (n:ℝ) := by
    by_contra! h
    linarith [mul_nonpos_of_nonpos_of_nonneg h (sub_pos.mpr ld).le]
  rw [ratio,le_div_iff₀ np]
  have lb : (⌊ρ*n⌋₊:ℝ) ≤ a n := by exact_mod_cast hk n ((le_max_left K M).trans hn)
  linarith [Nat.lt_floor_add_one (ρ*n)]

#print axioms same_input
#print axioms attained
#print axioms term_iff
#print axioms eventual
#print axioms lower_limit
end
end Queens.Series168
