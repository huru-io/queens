import Queens.Bounds.Fourier171.Cycle

namespace Queens.Fourier171
open Finset
noncomputable section

/-- The tail beyond the first ten ranks receives no gradient payment. -/
theorem tail (i : ℕ) (hi : 10 ≤ i) : beta + 1/price i ≤ loss i := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, i = t+5 := ⟨i-5,by omega⟩
  norm_num [price,loss,beta]

theorem all_ranks (x : ℕ → ℝ) {n : ℕ} (hn : 10 ≤ n) :
    beta * (∑ i ∈ range n, (x i)^2) + (∑ i ∈ range n, (x i)^2 / price i) ≤
      (∑ i ∈ range n, loss i * (x i)^2) + weight * grad x := by
  have h : (∑ i ∈ range n, (beta + 1/price i) * (x i)^2) ≤
      (∑ i ∈ range n, loss i * (x i)^2) + weight * grad x := by
    obtain ⟨t,rfl⟩ : ∃ t : ℕ, n = 10+t := ⟨n-10,by omega⟩
    rw [sum_range_add,sum_range_add]
    have add := sum_le_sum (s:=range t) (fun i _ =>
      mul_le_mul_of_nonneg_right (tail (10+i) (by omega)) (sq_nonneg (x (10+i))))
    linarith only [ten x,add]
  rw [mul_sum,← sum_add_distrib]
  refine le_trans (le_of_eq ?_) h
  exact sum_congr rfl fun i _ => by ring

/-- The sign multiplicity is included in both the mask and the price. -/
def mask (ν : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, 2 * (ν i)^2
def bill (ν : ℕ → ℝ) (n : ℕ) := ∑ i ∈ range n, 2 * price i * (ν i)^2

/-- The mask may be in a different order from the magnitudes. Only upper
bounds on its first four prefix sums and total squared mass are needed. -/
structure Caps (ν : ℕ → ℝ) (n : ℕ) : Prop where
  one : mask ν 1 ≤ 384042409/200000000
  two : mask ν 2 ≤ 746564009/200000000
  three : mask ν 3 ≤ 1077804009/200000000
  four : mask ν 4 ≤ 1378479609/200000000
  total : mask ν n ≤ 801/100

theorem price_split (ν : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) :
    bill ν n = bill ν 4 + 153/100 * (mask ν n - mask ν 4) := by
  obtain ⟨t,rfl⟩ : ∃ t : ℕ, n = 4+t := ⟨n-4,by omega⟩
  unfold bill mask
  rw [sum_range_add,sum_range_add]
  have h : (∑ i ∈ range t, 2 * price (4+i) * (ν (4+i))^2) =
      153/100 * ∑ i ∈ range t, 2 * (ν (4+i))^2 := by
    rw [mul_sum]
    apply sum_congr rfl
    intro i _
    have e : price (4+i) = 153/100 := by rw [Nat.add_comm]; rfl
    rw [e]
    ring
  rw [h]
  ring

theorem cap {ν : ℕ → ℝ} {n : ℕ} (hn : 4 ≤ n) (h : Caps ν n) :
    bill ν n ≤ 1771228170999 / 100000000000 := by
  rw [price_split ν hn]
  obtain ⟨a,b,c,d,e⟩ := h
  norm_num [bill,mask,sum_range_succ,price] at a b c d e ⊢
  linarith only [a,b,c,d,e]

/-- Equivalent to weighted Cauchy with the test parameter already substituted. -/
theorem young (p t v x : ℝ) (hp : 0 < p) :
    (2*t) * (v*x) ≤ x^2/p + t^2*(p*v^2) := by
  have e : x^2/p + t^2*(p*v^2) - (2*t) * (v*x) = (x-p*t*v)^2/p := by
    field_simp
    ring
  exact sub_nonneg.mp (e.symm ▸ div_nonneg (sq_nonneg _) hp.le)

theorem zero_mode (ν x : ℕ → ℝ) {n : ℕ} (hn : 4 ≤ n) (h : Caps ν n) (z : ℝ)
    (cancel : |z| ≤ 2 * ∑ i ∈ range n, ν i * x i) :
    beta * z^2 ≤ 2 * ∑ i ∈ range n, (x i)^2 / price i := by
  let t := beta * |z|
  have ht : 0 ≤ t := mul_nonneg beta_pos.le (abs_nonneg _)
  have s := sum_le_sum (s := range n) (fun i _ => young _ t (ν i) (x i) (price_pos i))
  rw [← mul_sum,sum_add_distrib,← mul_sum] at s
  have c : beta * bill ν n ≤ 1 := by
    have := mul_le_mul_of_nonneg_left (cap hn h) beta_pos.le
    unfold beta at *
    linarith
  have b : bill ν n = 2 * ∑ i ∈ range n, price i * (ν i)^2 := by
    unfold bill
    rw [mul_sum]
    exact sum_congr rfl fun _ _ => by ring
  rw [b] at c
  have e := mul_le_mul_of_nonneg_left cancel ht
  have f := mul_le_mul_of_nonneg_right c (mul_nonneg beta_pos.le (sq_nonneg |z|))
  rw [← sq_abs z]
  unfold t at s e
  linarith only [s,e,f]

theorem endpoint (ν x : ℕ → ℝ) {n : ℕ} (hn : 10 ≤ n) (h : Caps ν n) (z : ℝ)
    (cancel : |z| ≤ 2 * ∑ i ∈ range n, ν i * x i) :
    beta * (z^2 + 2 * ∑ i ∈ range n, (x i)^2) ≤
      2 * ((∑ i ∈ range n, loss i * (x i)^2) + weight * grad x) := by
  linarith only [all_ranks x hn,zero_mode ν x (by omega) h z cancel]

#print axioms all_ranks
#print axioms cap
#print axioms zero_mode
#print axioms endpoint
end
end Queens.Fourier171
