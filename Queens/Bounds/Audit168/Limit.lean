import Queens.Bounds.Audit168.Bridge
import Queens.Bounds.Audit168.Rates

namespace Queens.Audit168
open Finset Torus21 Torus21.Kind TorusBox15
open Audit159 (Input)
open Rounding (Cell)

theorem plan (b : Input) (σ U : ℝ) (h : ℕ) (odd : Odd ((b.n:ℤ)+h))
    (gap : 0 < (b.n:ℤ)-9*b.pins.length - 5*h)
    (peak : (b.n:ℝ) ≤ U * ((b.n:ℝ)-9*b.pins.length - 5*h))
    (slack : σ * ((b.n:ℝ)-b.pins.length+h) ≤ h) :
    Nonempty (Audit159.Plan b.frame b.E σ U) := by
  obtain ⟨R,bal,allowed,axes⟩ := retain (valid b) h
  obtain ⟨Z,u,fr⟩ := ordinary (valid b) (nodup_toList _) allowed axes (data odd bal) (by omega) gap
  let S := cells (b.n+h) R
  have hz : 0 < (Z:ℝ) := by exact_mod_cast fr.positive
  have hg : 0 < (b.n:ℝ)-9*b.pins.length - 5*h := by exact_mod_cast gap
  have hm : 0 < (b.m:ℝ) := by exact_mod_cast (show 0 < b.m by unfold Input.m; omega)
  have hL : 0 < (b.n:ℝ)-b.pins.length+h := by
    exact_mod_cast (show 0 < (b.n:ℤ)-b.pins.length+h by omega)
  have diag (a : Kind) (ha : a = plus ∨ a = minus) (d : ℤ) :
      (dot S.toList (physical a d) u : ℝ) / Z ≤ 1 - σ := by
    have e : ((b.n:ℝ)-b.pins.length+h) * (dot S.toList (physical a d) u : ℝ)
        ≤ ((b.n:ℝ)-b.pins.length)*Z := by exact_mod_cast fr.diags a ha d
    rw [div_le_iff₀ hz]
    apply le_of_mul_le_mul_left _ hL
    linarith only [e,mul_le_mul_of_nonneg_right slack hz.le]
  refine ⟨⟨weight b S u Z,?_,?_,?_,?_,?_⟩⟩
  · intro e _
    unfold weight
    have bound : 1 / ((b.n:ℝ)-9*b.pins.length - 5*h) ≤ U / b.m := by
      rw [div_le_div_iff₀ hg hm,one_mul]
      exact (show (b.m:ℝ) ≤ b.n by exact_mod_cast Nat.sub_le b.n b.pins.length).trans peak
    by_cases mem : decode b e ∈ S
    · rw [ite_eq_left mem]
      obtain ⟨nn,mx⟩ := fr.peak _ (mem_toList.mpr mem)
      have nonneg : 0 ≤ (u (decode b e) : ℝ) := by exact_mod_cast nn
      have cap : ((b.n:ℝ)-9*b.pins.length - 5*h) * (u (decode b e) : ℝ) ≤ Z := by
        exact_mod_cast mx
      refine ⟨div_nonneg nonneg hz.le,le_trans ?_ bound⟩
      rw [div_le_div_iff₀ hz hg,one_mul,mul_comm]
      exact cap
    · rw [ite_eq_right mem,zero_div]
      exact ⟨le_rfl,le_trans (by positivity) bound⟩
  · intro i
    obtain ⟨hi,free⟩ := (row_index b (b.r i)).mp ⟨i,rfl⟩
    rw [on_line fr (fun e => e.1 = i) row (b.r i) (fun _ => b.frame.r_inj.eq_iff.symm),
      fr.axes row (Or.inl rfl) _ hi free,div_self hz.ne']
  · intro j
    obtain ⟨hj,free⟩ := (col_index b (b.c j)).mp ⟨j,rfl⟩
    rw [on_line fr (fun e => e.2 = j) col (b.c j) (fun _ => b.frame.c_inj.eq_iff.symm),
      fr.axes col (Or.inr rfl) _ hj free,div_self hz.ne']
  · intro d
    rw [on_line fr (fun e => b.frame.sm e = d) plus d (fun _ => Iff.rfl)]
    exact diag plus (Or.inl rfl) d
  · intro d
    rw [on_line fr (fun e => b.frame.df e = d) minus d (fun _ => Iff.rfl)]
    exact diag minus (Or.inr rfl) d

theorem fractional (ρ : ℝ) (r0 : 0 ≤ ρ) (r1 : ρ < 1/9) : Audit159.Fractional ρ := by
  obtain ⟨σ,U,M,s,u,g⟩ := rates ρ r0 r1
  refine ⟨σ,U,M,s,u,?_⟩
  intro b large rate
  obtain ⟨h,o,hg,p,d⟩ := g b.n b.pins.length large rate
  exact plan b σ U h o hg p d

/-- Every fixed rate strictly below one ninth works on every sufficiently large ordinary board. -/
theorem below_ninth (ρ : ℝ) (r0 : 0 ≤ ρ) (r1 : ρ < 1/9) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C →
      (C.length : ℝ) ≤ ρ * n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c :=
  Audit159.ordinary ρ (by linarith) (fractional ρ r0 r1)

/-- The inclusive bound of 11.11% lies below the 1/9 endpoint of this argument. -/
theorem at_1111 :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C →
      10000 * C.length ≤ 1111 * n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c := by
  obtain ⟨N,h⟩ := below_ninth (1111/10000) (by norm_num) (by norm_num)
  refine ⟨N,?_⟩
  intro n C ok rate hn
  have hr : (10000 : ℝ) * C.length ≤ 1111 * n := by exact_mod_cast rate
  exact h n C ok (by linarith) hn

#print axioms plan
#print axioms fractional
#print axioms below_ninth
#print axioms at_1111
end Queens.Audit168
