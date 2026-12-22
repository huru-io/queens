import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Uniform coercivity and the sign of a finite inverse. No symmetry is needed. -/
namespace Queens.Inverse168
open Finset
noncomputable section
variable {ι : Type} [Fintype ι]

def act (A : ι → ι → ℝ) : (ι → ℝ) →ₗ[ℝ] (ι → ℝ) where
  toFun x i := ∑ j, A i j * x j
  map_add' x y := by
    ext i
    simp only [Pi.add_apply, mul_add, sum_add_distrib]
  map_smul' c x := by
    ext i
    simp only [Pi.smul_apply, RingHom.id_apply, smul_eq_mul, mul_sum]
    exact sum_congr rfl fun _ _ => by ring

def mass (x : ι → ℝ) : ℝ := ∑ i, (x i)^2
def form (A : ι → ι → ℝ) (x : ι → ℝ) : ℝ := ∑ i, x i * act A x i

def Coercive (A : ι → ι → ℝ) (n C : ℝ) : Prop :=
  ∀ x, n * mass x ≤ C * form A x

variable {A : ι → ι → ℝ} {n C : ℝ}

theorem act_def (A : ι → ι → ℝ) (x : ι → ℝ) (i : ι) :
    act A x i = ∑ j, A i j * x j := rfl

theorem mass_nn (x : ι → ℝ) : 0 ≤ mass x :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem zero_of_nonpos (hn : 0 < n) (hc : 0 < C) (bound : Coercive A n C)
    {x : ι → ℝ} (hx : form A x ≤ 0) : x = 0 := by
  have h : n * mass x ≤ n * 0 := by
    rw [mul_zero]
    exact (bound x).trans (mul_nonpos_of_nonneg_of_nonpos hc.le hx)
  have m := le_of_mul_le_mul_left h hn
  ext i
  have t : (x i)^2 ≤ mass x :=
    single_le_sum (f := fun j => (x j)^2) (fun j _ => sq_nonneg _) (mem_univ i)
  exact sq_eq_zero_iff.mp ((t.trans m).antisymm (sq_nonneg _))

theorem bijective (hn : 0 < n) (hc : 0 < C) (bound : Coercive A n C) :
    Function.Bijective (act A) := by
  have inj : Function.Injective (act A) := by
    intro x y eq
    have z : act A (x-y) = 0 := by rw [map_sub,eq,sub_self]
    exact sub_eq_zero.mp (zero_of_nonpos hn hc bound (x := x-y) (by simp [form,z]))
  exact ⟨inj,LinearMap.surjective_of_injective inj⟩

/-- Test the system against the negative part of a solution. At a negative
coordinate its positive part vanishes, leaving only nonpositive cross terms. -/
theorem maximum_principle (hn : 0 < n) (hc : 0 < C) (bound : Coercive A n C)
    (off : ∀ i j, i ≠ j → A i j ≤ 0)
    {y : ι → ℝ} (rhs : ∀ i, 0 ≤ act A y i) : ∀ i, 0 ≤ y i := by
  let z : ι → ℝ := fun i => max 0 (-y i)
  have h : form A z ≤ 0 := by
    apply sum_nonpos
    intro i _
    by_cases yi : 0 ≤ y i
    · have hz : z i = 0 := max_eq_left (by linarith)
      simp [hz]
    have u : act A (y+z) i ≤ 0 := by
      rw [act_def]
      apply sum_nonpos
      intro j _
      by_cases ij : i = j
      · subst j
        have hz : z i = - y i := max_eq_right (by linarith)
        simp [hz]
      have hz : -y j ≤ z j := le_max_right _ _
      exact mul_nonpos_of_nonpos_of_nonneg (off i j ij)
        (show 0 ≤ y j + z j by linarith)
    rw [map_add,Pi.add_apply] at u
    exact mul_nonpos_of_nonneg_of_nonpos (le_max_left _ _) (by linarith [rhs i])
  have e := zero_of_nonpos hn hc bound h
  intro i
  have t : -y i ≤ z i := le_max_right _ _
  rw [e,Pi.zero_apply] at t
  linarith

/-- The inverse is a linear map preserving the coordinatewise order. -/
theorem inverse (hn : 0 < n) (hc : 0 < C) (bound : Coercive A n C)
    (off : ∀ i j, i ≠ j → A i j ≤ 0) :
    ∃ B : (ι → ℝ) →ₗ[ℝ] (ι → ℝ), (∀ b, act A (B b) = b) ∧
      (∀ x, B (act A x) = x) ∧ Monotone B := by
  let e := LinearEquiv.ofBijective (act A) (bijective hn hc bound)
  let B := e.symm.toLinearMap
  have right (b) : act A (B b) = b := e.apply_symm_apply b
  refine ⟨B,right,fun x => e.symm_apply_apply x,?_⟩
  intro x y xy i
  have h : ∀ j, 0 ≤ act A (B y - B x) j := by
    intro j
    rw [map_sub,right,right,Pi.sub_apply]
    exact sub_nonneg.mpr (xy j)
  exact sub_nonneg.mp (maximum_principle hn hc bound off h i)

#print axioms bijective
#print axioms maximum_principle
#print axioms inverse
end
end Queens.Inverse168
