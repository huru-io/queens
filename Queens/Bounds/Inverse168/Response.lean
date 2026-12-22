import Queens.Bounds.Inverse168.Peak
import Queens.Bounds.Audit168.Padding

namespace Queens.Inverse168
open Finset Torus21 Torus21.Kind Audit168 TorusBox15
noncomputable section

variable {n k h : ℕ} {R : Keep}

/-- Integral Gram coefficients from the retained physical cells, viewed over the reals. -/
def matrix (n h : ℕ) (R : Keep) (i j : Label) : ℝ :=
  (Torus21.gram (cells (n+h) R).toList (hits ((n:ℤ)+h)) Prod.fst i j : ℝ)

/-- The exact margin and vector convention of the twelve-energy accounting. -/
def Margin (n h : ℕ) (R : Keep) : Prop :=
  ∀ x : Label → ℝ, 59 * (n:ℝ) * (∑ i ∈ labels R, (x i)^2) ≤
    16000000 * (∑ i ∈ labels R, x i * ∑ j ∈ labels R, matrix n h R i j * x j)

/-- A finite-dimensional system only has variables for retained labels. -/
def system (n h : ℕ) (R : Keep) (i j : ↥(labels R)) : ℝ :=
  matrix n h R i.val j.val

theorem size_bound (bal : Balanced n k h R) (half : 6*k+2*h ≤ n) :
    (Fintype.card ↥(labels R) : ℝ) ≤ 5*(n:ℝ) := by
  let J := fun a => (R a).image (Prod.mk a)
  have bd (a : Kind) : #(J a) ≤ #(R a) := card_image_le
  have sizes (a : Kind) := bal.size a
  have sr := sizes row
  have sc := sizes col
  have ss := sizes plus
  have sd := sizes minus
  simp only [size] at sr sc ss sd
  have a := card_union_le (J row) (J col)
  have b := card_union_le (J row ∪ J col) (J plus)
  have c := card_union_le (J row ∪ J col ∪ J plus) (J minus)
  have r := bd row
  have t := bd col
  have s := bd plus
  have d := bd minus
  rw [Fintype.card_coe]
  have le : #(J row ∪ J col ∪ J plus ∪ J minus) ≤ 5*n := by omega
  exact_mod_cast le

theorem signs (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R)
    (i j : ↥(labels R)) (ne : i ≠ j) :
    -1 ≤ system n h R i j ∧ system n h R i j ≤ 0 := by
  have d := Audit168.data odd bal
  have hi := mem_toList.mpr i.property
  have hj := mem_toList.mpr j.property
  have up := d.pair i.val hi j.val hj (fun e => ne (Subtype.ext e))
  have lo : 0 ≤ dot (cells (n+h) R).toList (hits ((n:ℤ)+h) i.val)
      (hits ((n:ℤ)+h) j.val) := by
    unfold dot total
    rw [sum_map_toList]
    refine sum_nonneg fun p _ => ?_
    unfold hits
    split <;> split <;> norm_num
  have sub : cross Prod.fst i.val.1 j.val ≤ 1 := by
    unfold cross mark
    split <;> omega
  have pair : -1 ≤ gram (cells (n+h) R).toList (hits ((n:ℤ)+h)) Prod.fst i.val j.val ∧
      gram (cells (n+h) R).toList (hits ((n:ℤ)+h)) Prod.fst i.val j.val ≤ 0 := by
    unfold gram
    constructor <;> omega
  unfold system matrix
  exact_mod_cast pair

theorem degree_bounds (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R)
    (half : 6*k+2*h ≤ n) (i : ↥(labels R)) :
    (n:ℝ)/2 ≤ system n h R i i ∧ system n h R i i ≤ (n:ℝ)-k := by
  have d := Audit168.data odd bal
  have hi := mem_toList.mpr i.property
  obtain ⟨lo,up⟩ := d.degree i.val hi
  have bd : (n:ℤ) ≤ 2 * total (cells (n+h) R).toList (hits ((n:ℤ)+h) i.val) := by
    cases e : i.val.1 <;> rw [e] at lo <;> simp only [Torus21.lower] at lo <;> omega
  unfold system matrix
  rw [degreeSq d i.val hi]
  constructor
  · rw [div_le_iff₀ (by norm_num),mul_comm]
    exact_mod_cast bd
  · exact_mod_cast up

theorem restricted (hn : 0 < n) (hyp : Margin n h R) :
    Coercive (system n h R) n 500000 := by
  classical
  intro v
  let x : Label → ℝ := fun i => if hi : i ∈ labels R then v ⟨i,hi⟩ else 0
  have keep (i : ↥(labels R)) : x i.val = v i := by simp [x,i.property]
  have m : ∑ i ∈ labels R, (x i)^2 = mass v := by
    rw [← sum_attach]
    exact sum_congr rfl fun i _ => by rw [keep i]
  have q : (∑ i ∈ labels R, x i * ∑ j ∈ labels R, matrix n h R i j * x j) =
      form (system n h R) v := by
    rw [← sum_attach]
    apply sum_congr rfl
    intro i _
    rw [keep i,← sum_attach]
    congr 1
    exact sum_congr rfl fun j _ => by rw [keep j]; rfl
  have claim := hyp x
  rw [m,q] at claim
  linarith only [claim,mul_nonneg (Nat.cast_pos.mpr hn : (0:ℝ) < n).le (mass_nn v)]

/-- The endpoint's only extra analytic input here is the quadratic margin.
The proof constructs the diagonal and off-diagonal bounds from the retained cells. -/
theorem response (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R) (hn : 0 < n)
    (half : 6*k+2*h ≤ n) (coercive : Margin n h R) :
    ∃ y : ↥(labels R) → ℝ,
      (∀ i : ↥(labels R), (∑ j : ↥(labels R),
        (Torus21.gram (cells (n+h) R).toList (hits ((n:ℤ)+h)) Prod.fst i.val j.val : ℝ) * y j) = 1) ∧
      ∀ i, 0 < y i ∧ 1 ≤ ((n:ℝ)-k)*y i ∧ y i ≤ 5000002/(n:ℝ) :=
  target (by exact_mod_cast hn : 0 < (n:ℝ)) (restricted hn coercive) (size_bound bal half)
    (signs odd bal) (degree_bounds odd bal half)

#print axioms size_bound
#print axioms signs
#print axioms degree_bounds
#print axioms restricted
#print axioms response
end
end Queens.Inverse168
