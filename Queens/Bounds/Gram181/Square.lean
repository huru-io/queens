import Queens.Bounds.Path180.Signals

namespace Queens.Gram181
open Finset Mask173 ZMod
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- The real part of each phase-aligned character is a feature. Its correlation
with any other feature sees both their sum and difference. -/
theorem features (S : Finset G) :
    ∃ p : G → G → ℝ, (∀ a, ∑ i ∈ S, p a i = ‖coeff (mask S) a‖) ∧
    ∀ a b, 2*(∑ i ∈ S, p a i * p b i) ≤
      ‖coeff (mask S) (a+b)‖ + ‖coeff (mask S) (a-b)‖ := by
  let F := coeff (mask S)
  choose u hu eu using fun a => Complex.exists_norm_eq_mul_self (F a)
  let c := fun k i : G => stdAddChar (-(i*k))
  have cs (k : G) : ∑ i ∈ S, c k i = F k := (Poll174.mask_sum S k).symm
  refine ⟨fun a i => (u a*c a i).re, ?_, ?_⟩
  · intro a
    rw [← Complex.re_sum,← mul_sum,cs,← eu,Complex.ofReal_re]
  intro a b
  have aux (t : ℂ) (ht : ‖t‖ = 1) (k : G) :
      ∑ i ∈ S, (t*c k i).re ≤ ‖F k‖ := by
    rw [← Complex.re_sum,← mul_sum,cs]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,ht,one_mul])
  have ident (i : G) : 2*((u a*c a i).re*(u b*c b i).re) =
      (u a*u b*c (a+b) i).re+(u a*conj (u b)*c (a-b) i).re := by
    have dif : c (a-b) i = c a i * conj (c b i) := by
      simp only [c,sub_eq_add_neg,mul_add,mul_neg,neg_add,AddChar.map_add_eq_mul,
        ← AddChar.map_neg_eq_conj]
    have add : c (a+b) i = c a i * c b i := by
      simp only [c,mul_add,neg_add,AddChar.map_add_eq_mul]
    rw [dif,add,mul_mul_mul_comm (u a) (u b),mul_mul_mul_comm (u a) (conj (u b)),← map_mul]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [mul_sum]
  simp_rw [ident]
  rw [sum_add_distrib]
  exact add_le_add (aux _ (by rw [norm_mul,hu,hu,one_mul]) (a+b))
    (aux _ (by rw [norm_mul,Complex.norm_conj,hu,hu,one_mul]) (a-b))

#print axioms features

theorem simultaneous (S : Finset G) (K : Finset ℕ) (r : ℕ → G) (x : ℕ → ℝ)
    (hx : ∀ a ∈ K, 0 ≤ x a) :
    (∑ a ∈ K, 2*x a*‖coeff (mask S) (r a)‖) ≤ (#S:ℝ) +
      ∑ a ∈ K, ∑ b ∈ K, x a*x b*
        ((‖coeff (mask S) (r a+r b)‖ + ‖coeff (mask S) (r a-r b)‖)/2) := by
  obtain ⟨p,hp,corr⟩ := features S
  have h (i : G) : (∑ a ∈ K, 2*x a*p (r a) i) ≤
      1 + ∑ a ∈ K, ∑ b ∈ K, x a*x b*(p (r a) i*p (r b) i) := by
    have e (a b : ℕ) : x a*x b*(p (r a) i*p (r b) i) = x a*p (r a) i*(x b*p (r b) i) := by ring
    have d (a : ℕ) : 2*x a*p (r a) i = 2*(x a*p (r a) i) := by ring
    simp_rw [e,d,← mul_sum]
    rw [← sum_mul]
    nlinarith only [sq_nonneg (1-∑ a ∈ K, x a*p (r a) i)]
  have t := sum_le_sum (s:=S) (fun i _ => h i)
  rw [sum_comm,sum_add_distrib,sum_const,nsmul_eq_mul,mul_one,
    sum_comm (s:=S) (t:=K)] at t
  simp_rw [← mul_sum,hp] at t
  refine t.trans (add_le_add le_rfl (sum_le_sum (fun a ha => ?_)))
  rw [sum_comm]
  refine sum_le_sum fun b hb => ?_
  rw [← mul_sum]
  exact mul_le_mul_of_nonneg_left (by linarith only [corr (r a) (r b)]) (mul_nonneg (hx a ha) (hx b hb))

#print axioms simultaneous

structure Profile (u : ℕ → ℝ) : Prop where
  bound : ∀ i, 0 ≤ u i ∧ u i ≤ 1
  zero : u 0 = 1
  mass : ∑ i ∈ range 16, u (i+1)^4 ≤ 2472564/1000000
  gram : ∀ (d : ℕ) (r : ℕ → ℕ) (x : ℕ → ℝ), (∀ a ∈ range d, 0 ≤ x a) →
    (∑ a ∈ range d, 2*x a*u (r a)) ≤ 1 +
      ∑ a ∈ range d, ∑ b ∈ range d, x a*x b*
        ((u (r a+r b) + u (r a-r b+(r b-r a)))/2)

theorem sample (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N) (a : G) (ha : a ≠ 0) :
    Profile (fun i => nu S ((i:G)*a)) := by
  have h := Path180.sample rough S dense small a ha
  have pos : 0 < #S := by have := NeZero.pos N; omega
  refine ⟨h.bound,?_,h.mass,?_⟩
  · rw [Nat.cast_zero,zero_mul,nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  intro d r x hx
  have diff (i j : ℕ) : nu S (((i-j+(j-i):ℕ):G)*a) = nu S ((i:G)*a-(j:G)*a) := by
    rcases le_total i j with lt|lt
    · rw [Nat.sub_eq_zero_of_le lt,zero_add,Nat.cast_sub lt,sub_mul,← neg_sub,nu,
          Mask173.reflect,Complex.norm_conj]
      rfl
    · rw [Nat.sub_eq_zero_of_le lt,add_zero,Nat.cast_sub lt,sub_mul]
  simp_rw [diff,Nat.cast_add,add_mul]
  have p : (0:ℝ) < #S := by exact_mod_cast pos
  have t := (div_le_div_iff_of_pos_right p).mpr
    (simultaneous S (range d) (fun i => (r i:G)*a) x hx)
  rw [add_div,div_self p.ne'] at t
  simp_rw [nu,← add_div,div_right_comm _ (#S:ℝ) (2:ℝ),← mul_div_assoc,← Finset.sum_div]
  simpa only [← mul_div_assoc,← Finset.sum_div] using t

#print axioms sample
end
end Queens.Gram181
