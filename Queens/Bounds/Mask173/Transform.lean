import Mathlib.Analysis.Fourier.ZMod

namespace Queens.Mask173
open ZMod Finset
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def coeff (f : G → ℝ) : G → ℂ := dft (fun i => (f i : ℂ))

theorem reflect (f : G → ℝ) (k : G) : coeff f (-k) = conj (coeff f k) := by
  simp only [coeff, dft_apply, smul_eq_mul, map_sum, map_mul, Complex.conj_ofReal,
    mul_neg, ← AddChar.map_neg_eq_conj]

theorem adjacent (f g : G → ℂ) :
    ∑ k, dft f k * g k = ∑ j, f j * dft g j := by
  simp only [dft_apply,smul_eq_mul,sum_mul,mul_sum]
  rw [sum_comm]
  apply sum_congr rfl
  intro x _
  apply sum_congr rfl
  intro y _
  rw [mul_comm x y]
  ring

theorem mixed (f g : G → ℝ) :
    ∑ k, coeff f k * coeff g (-k) = (N:ℂ) * ∑ j, (f j:ℂ) * g j := by
  unfold coeff
  rw [adjacent, ← dft_comp_neg, dft_dft, mul_sum]
  apply sum_congr rfl
  intro j _
  simp only [neg_neg,smul_eq_mul]
  ring

theorem parseval (f : G → ℝ) :
    ∑ k, ‖coeff f k‖^2 = (N:ℝ) * ∑ j, (f j)^2 := by
  have h := mixed f f
  simp_rw [reflect,Complex.mul_conj,Complex.normSq_eq_norm_sq,←sq] at h
  apply Complex.ofReal_injective
  push_cast at h ⊢
  exact h

#print axioms reflect
#print axioms mixed
#print axioms parseval

end
end Queens.Mask173

namespace Queens.Mask173
open ZMod Finset
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def mask (S : Finset G) (x : G) : ℝ := if x ∈ S then 1 else 0

def nu (S : Finset G) (k : G) : ℝ := ‖coeff (mask S) k‖ / #S

theorem maskZero (S : Finset G) : coeff (mask S) 0 = (#S:ℂ) := by
  rw [coeff,dft_apply_zero,← Complex.ofReal_sum]
  simp [mask]

theorem maskSq (S : Finset G) : ∑ j, (mask S j)^2 = (#S:ℝ) := by
  simp [mask,ite_pow]

theorem mass (S : Finset G) (hs : 0 < #S) :
    ∑ k ∈ univ.erase (0:G), nu S k ^ 2 = (N:ℝ)/#S - 1 := by
  have nz : (#S:ℝ) ≠ 0 := by positivity
  have base := sum_erase_add univ (fun k => nu S k ^ 2) (mem_univ (0:G))
  have zero : nu S 0 = 1 := by rw [nu,maskZero,Complex.norm_natCast,div_self nz]
  have total : (∑ k, nu S k ^ 2) = (N:ℝ)/#S := by
    simp only [nu,div_pow,← sum_div,parseval,maskSq]
    field_simp
  rw [zero,one_pow,total] at base
  exact eq_sub_of_add_eq base

theorem cancel (S : Finset G) (hs : 0 < #S) (f : G → ℝ) (zero : ∀ i ∈ S, f i = 0) :
    ‖coeff f 0‖ ≤ ∑ k ∈ univ.erase (0:G), nu S k * ‖coeff f k‖ := by
  let p := fun k => coeff (mask S) k * coeff f (-k)
  have h : ∑ k, p k = 0 := by
    unfold p
    rw [mixed]
    have zz : ∀ i, ((mask S i:ℝ):ℂ) * f i = 0 := by
      intro i
      by_cases e : i ∈ S
      · simp [zero _ e]
      · simp [mask,e]
    simp only [zz,sum_const_zero,mul_zero]
  have eq : (∑ k ∈ univ.erase (0:G), p k) = -p 0 :=
    eq_neg_of_add_eq_zero_left ((sum_erase_add univ p (mem_univ (0:G))).trans h)
  have t := norm_sum_le (univ.erase (0:G)) p
  rw [eq,norm_neg] at t
  unfold p at t
  simp only [maskZero,neg_zero,norm_mul,Complex.norm_natCast] at t
  apply (mul_le_mul_iff_right₀ (show 0 < (#S:ℝ) by positivity)).mp
  refine t.trans ?_
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [reflect, Complex.norm_conj, nu, ← mul_assoc, mul_div_cancel₀ _ (by positivity)]

#print axioms mass
#print axioms cancel
end
end Queens.Mask173

namespace Queens.Mask173
open Finset
noncomputable section
variable {N m : ℕ} [NeZero N]
local notation "G" => ZMod N

structure Pairs (l : ℕ → G) (m : ℕ) : Prop where
  nz : ∀ i ∈ range m, l i ≠ 0
  complete : ∀ a : G, a ≠ 0 → ∃ i ∈ range m, l i = a ∨ l i = -a
  unique : ∀ i ∈ range m, ∀ j ∈ range m, l i = l j ∨ l i = -l j → i = j

theorem pairSum (unit : IsUnit (2:G)) (l : ℕ → G) (P : Pairs l m)
    (f : G → ℝ) (even : ∀ k, f (-k) = f k) :
    ∑ k ∈ univ.erase (0:G), f k = 2 * ∑ i ∈ range m, f (l i) := by
  let r := fun i => -l i
  have eq : univ.erase (0:G) = (range m).image l ∪ (range m).image r := by
    ext a
    simp only [mem_erase,mem_univ,and_true,mem_union,mem_image]
    constructor
    · intro h
      obtain ⟨i,hi,e|e⟩ := P.complete a h
      · exact Or.inl ⟨i, hi, e⟩
      · exact Or.inr ⟨i, hi, by simp [r,e]⟩
    · rintro (⟨i,hi,rfl⟩|⟨i,hi,rfl⟩)
      · exact P.nz i hi
      · exact neg_ne_zero.mpr (P.nz i hi)
  have dis : Disjoint ((range m).image l) ((range m).image r) := by
    rw [disjoint_left]
    intro a ha hb
    obtain ⟨i,hi,rfl⟩ := mem_image.mp ha
    obtain ⟨j,hj,e⟩ := mem_image.mp hb
    have ij := P.unique i hi j hj (Or.inr e.symm)
    subst j
    apply P.nz i hi
    apply unit.mul_right_inj.mp
    rw [mul_zero,two_mul]
    exact eq_neg_iff_add_eq_zero.mp e.symm
  have inj : Set.InjOn l ↑(range m) := fun i hi j hj e => P.unique i hi j hj (Or.inl e)
  have inj' : Set.InjOn r ↑(range m) :=
    fun i hi j hj e => inj hi hj (neg_inj.mp e)
  rw [eq,sum_union dis,sum_image inj,sum_image inj',two_mul]
  simp only [r,even]

theorem ranked (unit : IsUnit (2:G)) (l : ℕ → G) (P : Pairs l m)
    (S : Finset G) (hs : 0 < #S) (dense : 1111*N ≤ 10000*#S)
    (f : G → ℝ) (zero : ∀ i ∈ S, f i = 0) :
    (∑ i ∈ range m, 2*(nu S (l i))^2) ≤ 801/100 ∧
    ‖coeff f 0‖ ≤ 2 * ∑ i ∈ range m, nu S (l i) * ‖coeff f (l i)‖ ∧
    ‖coeff f 0‖^2 + 2 * ∑ i ∈ range m, ‖coeff f (l i)‖^2 = (N:ℝ)*∑ j, (f j)^2 := by
  have ev (g : G → ℝ) (k : G) : ‖coeff g (-k)‖ = ‖coeff g k‖ := by
    rw [reflect, Complex.norm_conj]
  have ne (k : G) : nu S (-k) = nu S k := by simp only [nu,ev]
  refine ⟨?_,?_,?_⟩
  · have p := pairSum unit l P (fun k => nu S k ^ 2) (fun k => by rw [ne])
    rw [← mul_sum,← p,mass _ hs]
    have d : 1111*(N:ℝ) ≤ 10000*#S := by exact_mod_cast dense
    rw [sub_le_iff_le_add,div_le_iff₀ (by positivity)]
    linarith [Nat.cast_nonneg (α:=ℝ) (#S)]
  · have t := cancel S hs f zero
    rw [pairSum unit l P _ (fun k => by rw [ev,ne])] at t
    exact t
  · have p := pairSum unit l P (fun k => ‖coeff f k‖^2) (fun k => by rw [ev])
    rw [← p,add_comm,sum_erase_add _ _ (mem_univ _),parseval]

#print axioms pairSum
#print axioms ranked
end
end Queens.Mask173
