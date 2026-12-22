import Queens.Bounds.Poll174.Budget

namespace Queens.Tight177
open Finset Mask173
noncomputable section

/-- The old ordinary threshold has already handled the complementary branch. -/
theorem density {n k h : ℕ} (old : ¬ 10000000*k ≤ 1121368*n)
    (pad : 5000000*h ≤ n) : 560684*(n+h) ≤ 5000001*k := by omega

variable {N m : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Both signs of every nonzero pair. No restriction on the ordering. -/
theorem second (unit : IsUnit (2:G)) (l : ℕ → G) (P : Pairs l m)
    (S : Finset G) (dense : 560684*N ≤ 5000001*S.card) :
    (∑ i ∈ range m, 2*(nu S (l i))^2) ≤ 4439317/560684 := by
  have pos := NeZero.pos N
  have hs : 0 < #S := by omega
  have sym (k : G) : nu S (-k)^2 = nu S k^2 := by
    simp only [nu,Mask173.reflect,Complex.norm_conj]
  rw [← mul_sum,← pairSum unit l P (fun k => nu S k^2) sym,mass S hs]
  have d : 560684*(N:ℝ) ≤ 5000001*#S := by exact_mod_cast dense
  rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  linarith only [d]

omit [NeZero N] in
theorem numerical {k E H : ℕ} (d : 560684*N ≤ 5000001*k)
    (h : 1121*H ≤ k) (lo : 1122 ≤ k)
    (e : 6*E ≤ 2*(2*k^3+k) + 3*(k-1)*H^2) :
    886982603470712496*N*E ≤ 5273223791736214085*k^4 := by
  have s := Nat.mul_le_mul_right k (Nat.pow_le_pow_left lo 2)
  have u := Nat.mul_le_mul_right k (Nat.pow_le_pow_left h 2)
  have v := Nat.mul_le_mul_right (H^2) (Nat.sub_le k 1)
  have a : 4745895745932*E ≤ 3163933642255*k^3 := by linarith only [s,u,v,e]
  linarith only [Nat.mul_le_mul_right k a,Nat.mul_le_mul_right E d]

theorem raw (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N) :
    886982603470712496*N*(∑ x, (Poll174.rep S S x)^2) ≤ 5273223791736214085*S.card^4 := by
  have hn := Nat.le_of_dvd (NeZero.pos N) (Nat.minFac_dvd N)
  have big := Nat.mul_le_mul_right (N/N.minFac) rough.le
  have le := Nat.mul_div_le N N.minFac
  exact numerical dense (by omega) (by omega) (Poll174.collision S small)

theorem full (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N) :
    (∑ k, nu S k ^ 4) ≤ 5273223791736214085/886982603470712496 := by
  have pos := NeZero.pos N
  have kp : 0 < (#S:ℝ) := by exact_mod_cast (show 0 < #S by omega)
  simp only [nu,div_pow,← sum_div,Poll174.fourth]
  rw [div_le_iff₀ (by positivity)]
  have r : 886982603470712496*(N:ℝ)*((∑ x, (Poll174.rep S S x)^2 : ℕ):ℝ) ≤
      5273223791736214085*(#S:ℝ)^4 := by
    exact_mod_cast raw S rough dense small
  linarith only [r]

/-- One representative of every nonzero pair, no factor two. -/
theorem budget (unit : IsUnit (2:G)) (l : ℕ → G) (P : Pairs l m)
    (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N) :
    (∑ i ∈ range m, nu S (l i)^4) ≤ 4386241188265501589/1773965206941424992 := by
  have pos := NeZero.pos N
  have nz : (#S:ℝ) ≠ 0 := by exact_mod_cast (show #S ≠ 0 by omega)
  have z : nu S 0 = 1 := by rw [nu,maskZero,Complex.norm_natCast,div_self nz]
  have e := sum_erase_add univ (fun k => nu S k ^ 4) (mem_univ (0:G))
  have sym (k : G) : nu S (-k)^4 = nu S k^4 := by
    simp only [nu,Mask173.reflect,Complex.norm_conj]
  rw [pairSum unit l P _ sym,z,one_pow] at e
  linarith only [e,full S rough dense small]

/-- Convenient upper bounds rounded outwards to six decimal places. -/
theorem rounded (unit : IsUnit (2:G)) (l : ℕ → G) (P : Pairs l m)
    (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N) :
    (∑ i ∈ range m, 2*(nu S (l i))^2) ≤ 7917681/1000000 ∧
    (∑ i ∈ range m, nu S (l i)^4) ≤ 2472564/1000000 :=
  ⟨(second unit l P S dense).trans (by norm_num),
    (budget unit l P S rough dense small).trans (by norm_num)⟩

#print axioms density
#print axioms second
#print axioms numerical
#print axioms raw
#print axioms full
#print axioms budget
#print axioms rounded
end
end Queens.Tight177
