import Queens.Bounds.Realize201.Fiber
import Queens.Bounds.Sinc201.Defs

namespace Queens.Realize201
open Finset Mask173 ZMod Sinc201
open scoped Real ComplexConjugate
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem angle (a x : G) :
    ((x*a).val:ℝ)/N = (index a x:ℝ) / addOrderOf a := by
  have fact : (width a:ℝ)*addOrderOf a = N := by exact_mod_cast size a
  have mult : (width a:ℝ)*index a x = (x*a).val := by exact_mod_cast recover a x
  have hn : 0 < (N:ℝ) := by exact_mod_cast NeZero.pos N
  have hd : 0 < (addOrderOf a:ℝ) := by exact_mod_cast addOrderOf_pos a
  rw [div_eq_div_iff hn.ne' hd.ne',← fact,← mult]
  ring

theorem character (a x : G) (j : ℕ) :
    stdAddChar (-(x*((j:G)*a))) = wave (addOrderOf a) j (index a x) := by
  rw [show -(x*((j:G)*a)) = j • (-(x*a)) by rw [nsmul_eq_mul];ring,
      AddChar.map_nsmul_eq_pow,AddChar.map_neg_eq_conj,stdAddChar_apply,
      toCircle_eq_circleExp,Circle.coe_exp,← Complex.exp_conj,← Complex.exp_nat_mul,
      angle,wave]
  simp only [map_mul,Complex.conj_ofReal,Complex.conj_I]
  congr 1
  push_cast
  ring

theorem total (a : G) (k j : ℕ) (hk : k ≤ addOrderOf a) :
    coeff (mask (block a k)) ((j:G)*a) =
    (width a:ℂ) * ∑ i ∈ range k, wave (addOrderOf a) j i := by
  let f := fun p : ℕ × ℕ => wave (addOrderOf a) j p.1
  have eq := sum_image (s:=block a k) (f:=f) (injective a).injOn
  rw [partial_box a k hk,sum_product] at eq
  rw [Poll174.mask_sum]
  simp_rw [character]
  change (∑ x ∈ block a k, f (key a x)) = _
  rw [← eq]
  simp [f,sum_const,nsmul_eq_mul,mul_sum]

theorem amplitude (a : G) (k j : ℕ) (hk : k ≤ addOrderOf a) :
    nu (block a k) ((j:G)*a) = mean (addOrderOf a) k j := by
  rw [nu,total a k j hk,norm_mul,Complex.norm_natCast,length a k hk,Nat.cast_mul,mean]
  have hw : (0:ℝ) < width a := by exact_mod_cast width_pos a
  rw [mul_comm (k:ℝ),mul_div_mul_left _ _ hw.ne']

#print axioms angle
#print axioms character
#print axioms total
#print axioms amplitude
end
end Queens.Realize201
