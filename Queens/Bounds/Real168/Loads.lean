import Queens.Bounds.Audit168.Limit

/-! Extract common axis and diagonal loads from the real retained-label system.
No assumption on the sign of the elementary row-sum bound is used. -/
namespace Queens.Real168
open Finset Torus21 Torus21.Kind TorusBox15 Audit168
noncomputable section
variable {p : Point} {n k h N : ℕ} {R : Keep}

def entry (N : ℕ) (j : Label) (p : Point) := (hits N j p : ℝ)
def crossClass (a : Kind) (j : Label) := (cross Prod.fst a j : ℝ)
def raw (N : ℕ) (y : ↥(labels R) → ℝ) (p : Point) :=
  ∑ j : ↥(labels R), entry N j.val p * y j
def common (y : ↥(labels R) → ℝ) (a : Kind) :=
  1 + ∑ j : ↥(labels R), crossClass a j.val * y j

def System (N : ℕ) (y : ↥(labels R) → ℝ) : Prop :=
  ∀ i : ↥(labels R), (∑ j : ↥(labels R),
    (gram (cells N R).toList (hits N) Prod.fst i.val j.val : ℝ) * y j) = 1

theorem coeTotal (R : Keep) (v : Label → ℤ) :
    (∑ i : ↥(labels R), (v i.val : ℝ)) = (total (labels R).toList v : ℝ) := by
  rw [sum_coe_sort (labels R) (fun i => (v i : ℝ))]
  unfold total
  rw [sum_map_toList,Int.cast_sum]

theorem four_hits (hp : p ∈ cells N R) :
    (∑ j : ↥(labels R), entry N j.val p) = 4 := by
  unfold entry
  rw [coeTotal R (fun j => hits N j p)]
  have one (a : Kind) : dot (labels R).toList (mark Prod.fst a) (fun j => hits N j p) = 1 :=
    Audit168.unique N hp a
  rw [Torus21.partition _ Prod.fst,one,one,one,one]
  norm_num

theorem other_classes (bal : Balanced n k h R) :
    (∑ j : ↥(labels R), crossClass row j.val) = 3*((n:ℝ)-k) + 2*h := by
  unfold crossClass
  rw [coeTotal R (cross Prod.fst row)]
  have e (a : Kind) (ne : a ≠ row) :
      dot (labels R).toList (mark Prod.fst a) (cross Prod.fst row)
        = Torus21.size ((n:ℤ)-k) ((n:ℤ)-k+h) a := by
    rw [Torus21.constant _ _ _ 1 (by
      rintro j _
      by_cases ha : j.1 = a
      · simp [cross,mark,ha,ne]
      · simp [mark,ha]), count_marks, Int.mul_one]
    exact bal.size a
  have z : dot (labels R).toList (mark Prod.fst row) (cross Prod.fst row) = 0 := by
    rw [Torus21.constant _ _ _ 0 (by
      rintro j _
      by_cases ha : j.1 = row <;> simp [cross,mark,ha]), Int.mul_zero]
  rw [Torus21.partition _ Prod.fst,z,e col (by decide),e plus (by decide),e minus (by decide)]
  simp only [Torus21.size, Int.cast_add, Int.cast_sub, Int.cast_natCast, Int.cast_zero]
  ring

theorem entry_nn (N : ℕ) (j : Label) (p : Point) : 0 ≤ entry N j p := by
  unfold entry hits
  split <;> simp

theorem crossClass_nn (a : Kind) (j : Label) : 0 ≤ crossClass a j := by
  unfold crossClass cross mark
  split <;> simp

theorem dot_cast (S : Finset Point) (N : ℕ) (i j : Label) :
    (dot S.toList (hits N i) (hits N j) : ℝ) =
      ∑ p ∈ S, entry N i p * entry N j p := by
  unfold entry dot total
  rw [sum_map_toList, Int.cast_sum]
  simp only [Int.cast_mul]

theorem equal_load {y : ↥(labels R) → ℝ} (eq : System N y) (a : Kind) {z : ℤ}
    (mem : z ∈ R a) :
    ∑ p ∈ slice N R a z, raw N y p = common y a := by
  have e := eq ⟨(a,z),mem_labels.mpr mem⟩
  simp only [gram, Int.cast_sub, sub_mul, sum_sub_distrib, dot_cast, sum_mul] at e
  have balance : (∑ j : ↥(labels R), ∑ p ∈ cells N R,
      entry N (a,z) p * entry N j.val p * y j) = common y a :=
    sub_eq_iff_eq_add.mp e
  rw [sum_comm] at balance
  rw [← balance, slice, sum_filter]
  refine sum_congr rfl ?_
  intro p _
  by_cases m : atLine N a p = z
  · rw [ite_eq_left m]
    have one : entry N (a,z) p = 1 := by
      unfold atLine at m
      simp [entry,hits,m]
    simp only [raw,one,one_mul]
  · rw [ite_eq_right m]
    have zero : entry N (a,z) p = 0 := by
      unfold atLine at m
      simp [entry,hits,m]
    simp only [zero,zero_mul,sum_const_zero]

theorem same_total {y : ↥(labels R) → ℝ} (eq : System N y) (a : Kind) :
    (#(R a) : ℝ) * common y a = ∑ p ∈ cells N R, raw N y p := by
  calc
    _ = ∑ _ ∈ R a, common y a := by simp
    _ = ∑ z ∈ R a, ∑ p ∈ slice N R a z, raw N y p :=
      sum_congr rfl fun _ hz => (equal_load eq a hz).symm
    _ = _ := by
      simp only [slice,sum_filter]
      rw [sum_comm]
      apply sum_congr rfl
      intro p hp
      rw [sum_eq_single_of_mem (atLine N a p) (kept hp a)]
      · simp
      · intro z _ nz
        exact ite_eq_right (Ne.symm nz)

#print axioms four_hits
#print axioms other_classes
#print axioms equal_load
#print axioms same_total
end
end Queens.Real168
