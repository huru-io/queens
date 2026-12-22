import Queens.Bounds.Prefix183.Bound
import Queens.Bounds.Poll174.Identity
import Queens.Bounds.Chain178.Clip

namespace Queens.Layer186
open Finset Mask173 Prefix183 ZMod
open scoped ComplexConjugate Real
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem reflection (S : Finset G) (a : G) :
    coeff (mask (S.image Neg.neg)) a = conj (coeff (mask S) a) := by
  rw [← Mask173.reflect,Poll174.mask_sum,Poll174.mask_sum,sum_image (neg_injective.injOn)]
  simp only [neg_mul,mul_neg]

/-- The balance of every physical difference label is its true ordered multiplicity. -/
theorem identity (S : Finset G) (a : G) :
    ∑ x, (differences S x : ℝ)*(stdAddChar (-(x*a))).re = ‖coeff (mask S) a‖^2 := by
  have cor := Poll174.convolution S (S.image Neg.neg) a
  rw [reflection,Complex.mul_conj,Complex.normSq_eq_norm_sq] at cor
  have t := congrArg Complex.re cor
  rw [coeff,dft_apply,Complex.re_sum,Complex.ofReal_re] at t
  refine Eq.trans ?_ t
  apply sum_congr rfl
  intro x _
  rw [difference_rep,smul_eq_mul,Complex.mul_re,Complex.ofReal_im,
    Complex.ofReal_re,mul_zero,sub_zero,mul_comm]

def phase (a x : G) : ℝ := 2*π*((x*a).val/(N:ℝ))

theorem character (a x : G) :
    (stdAddChar (-(x*a))).re = Real.cos (phase a x) := by
  rw [AddChar.map_neg_eq_conj,Complex.conj_re,stdAddChar_apply,
    toCircle_eq_circleExp,Circle.coe_exp,Complex.exp_ofReal_mul_I_re]
  rfl

theorem energy (S : Finset G) (pos : 0 < S.card) (a : G) :
    (∑ x, (differences S x : ℝ) * (1 - Real.cos (phase a x))) / (S.card:ℝ)^2 =
      1 - nu S a ^ 2 := by
  have cs : (S.image Neg.neg).card = S.card := card_image_of_injective S neg_injective
  have total : (∑ x, (differences S x:ℝ)) = (S.card:ℝ)^2 := by
    simp_rw [difference_rep,← Nat.cast_sum,Poll174.total,cs,Nat.cast_mul,sq]
  simp_rw [mul_sub,mul_one,← character]
  rw [sum_sub_distrib,total,identity,sub_div,div_self (by positivity),nu,div_pow]

#print axioms reflection
#print axioms identity
#print axioms character
#print axioms energy
end
end Queens.Layer186

namespace Queens.Layer186
open Finset Mask173 Prefix183 ZMod
open scoped ComplexConjugate Real
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem twice (a x : G) :
    Real.cos (phase (2*a) x) = Real.cos (2 * phase a x) := by
  rw [← character,Real.cos_two_mul,← character]
  have eq : -(x*(2*a)) = -(x*a)+ -(x*a) := by ring
  rw [eq,AddChar.map_add_eq_mul,Complex.mul_re]
  let z := stdAddChar (-(x*a))
  have unit : z.re^2 + z.im^2 = 1 := by
    simp only [sq,← Complex.normSq_apply,Complex.normSq_eq_norm_sq]
    simp [z,stdAddChar_apply]
  change z.re*z.re-z.im*z.im = 2*z.re^2-1
  nlinarith only [unit]

/-- The two harmonics must use the same phase. -/
def cost (θ : ℝ) : ℝ :=
  (1021/1000)*(1-Real.cos θ) + (1088/1000)*(1-Real.cos (2*θ))

theorem pair (S : Finset G) (pos : 0 < S.card) (a : G) :
    (∑ x, (differences S x : ℝ) * cost (phase a x)) / (S.card:ℝ)^2 =
      (1021/1000)*(1-nu S a^2) + (1088/1000)*(1-nu S (2*a)^2) := by
  rw [← energy S pos a,← energy S pos (2*a),← mul_div_assoc,← mul_div_assoc,← add_div,
      mul_sum,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [cost,twice]
  ring

theorem tangent (u v : ℝ) (hu : u ≤ 1) (hv : v ≤ 1)
    (h : 20784558/100000000 ≤ (1021/1000)*(1-u^2)+(1088/1000)*(1-v^2)) :
    100148/1000000 ≤ Chain178.c u + Chain178.c v := by
  rcases Chain178.splitCut u with a|a <;> rcases Chain178.splitCut v with b|b
  · linarith only [a,b]
  · linarith only [a,b,hv]
  · linarith only [a,b,hu]
  · nlinarith only [a,b,h,sq_nonneg (1021*u-1000),sq_nonneg (1088*v-1000)]

def value (I : Finset ℕ) (T : ℕ → Finset G) (g : ℕ → ℝ) : ℝ :=
  ∑ i ∈ I, g i * ((max 0 (1 - (((T i).card:ℝ)/N)/(2*(560684/5000001))))^2 -
    1/(2*(10000*(560684/5000001))^2))

/-- Supply a finite pointwise minorant on the phase grid. -/
theorem edge (S : Finset G) (rough : 10000 < N.minFac)
    (density : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N) (a : G)
    (I : Finset ℕ) (T : ℕ → Finset G) (g : ℕ → ℝ)
    (positive : ∀ i ∈ I, 0 ≤ g i)
    (lower : ∀ x, ∑ i ∈ I, (if x ∈ T i then 0 else g i) ≤ cost (phase a x))
    (enough : 20784558/100000000 ≤ value I T g) :
    100148/1000000 ≤ Chain178.c (nu S a) + Chain178.c (nu S (2*a)) := by
  have pos : 0 < S.card := by have := NeZero.pos N; omega
  have ub (k : G) : nu S k ≤ 1 := by
    refine (Arc175.nu_le S pos k).trans ?_
    rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  apply tangent _ _ (ub _) (ub _)
  rw [← pair S pos a]
  have den : (560684:ℝ)*N ≤ 5000001*S.card := by exact_mod_cast density
  have bound := layers S 10000 (560684/5000001) (by decide) rough.le (by norm_num)
    (by linarith only [den]) small I T g _ positive lower
  exact enough.trans (by simpa only [value,Nat.cast_ofNat] using bound)

#print axioms twice
#print axioms pair
#print axioms tangent
#print axioms edge
end
end Queens.Layer186

namespace Queens.Layer186
open Finset
noncomputable section

def level (z : ℝ) := (5373/1000)*z - (2176/1000)*z^2

/-- Beyond a low level the cost may decrease, but never below that level. -/
theorem minorant (θ z : ℝ) (small : z ≤ 1/4) (far : z ≤ 1-Real.cos θ) :
    level z ≤ cost θ := by
  have factor : 0 ≤ 5373/1000 - (2176/1000)*(1-Real.cos θ+z) := by
    linarith only [small,Real.neg_one_le_cos θ]
  rw [cost,Real.cos_two_mul,level]
  nlinarith only [mul_nonneg (sub_nonneg.mpr far) factor]

/-- Any finite telescope of low levels supplies the pointwise hypothesis for edge. -/
theorem telescope (θ : ℝ) (z : ℕ → ℝ) (m : ℕ) (zero : z 0 = 0)
    (small : ∀ i ∈ range m, z (i+1) ≤ 1/4)
    (mono : ∀ i ∈ range m, level (z i) ≤ level (z (i+1))) :
    ∑ i ∈ range m, (if 1-Real.cos θ < z (i+1) then 0 else level (z (i+1))-level (z i)) ≤
      cost θ := by
  induction m with
  | zero =>
    rw [sum_range_zero,cost]
    exact add_nonneg (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
      (mul_nonneg (by norm_num) (sub_nonneg.mpr (Real.cos_le_one _)))
  | succ m ih =>
    rw [sum_range_succ]
    split
    · rw [add_zero]
      exact ih (fun i h => small i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp h))))
        (fun i h => mono i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp h))))
    · rename_i far
      have h : ∑ i ∈ range m, (if 1-Real.cos θ < z (i+1) then 0 else
          level (z (i+1))-level (z i)) ≤ ∑ i ∈ range m, (level (z (i+1))-level (z i)) := by
        refine sum_le_sum fun i hi => ?_
        split
        · exact sub_nonneg.mpr (mono i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))
        · exact le_rfl
      rw [sum_range_sub (fun i => level (z i)),zero,show level 0 = 0 by norm_num [level]] at h
      linarith only [h,minorant θ _ (small m (mem_range.mpr (by omega))) (le_of_not_gt far)]

#print axioms minorant
#print axioms telescope
end
end Queens.Layer186
