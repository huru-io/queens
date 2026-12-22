import Queens.Bounds.Inverse168.Expand

namespace Queens.Inverse168
open Finset Torus21 Torus21.Kind Audit168
open Links168 (Vec ZeroOut mass4)
noncomputable section

variable {n k h N : ℕ} {R : Keep} {p : Point}

/-- Exchange the two label sums with the cell sum. All sets are finite. -/
theorem gram_exchange {I P : Type} (L : Finset I) (S : Finset P)
    (w : I → P → ℝ) (x : I → ℝ) :
    (∑ i ∈ L, x i * ∑ j ∈ L, (∑ p ∈ S, w i p * w j p) * x j) =
      ∑ p ∈ S, (∑ i ∈ L, x i * w i p)^2 := by
  let c := fun p => ∑ j ∈ L, x j * w j p
  have one (i : I) :
      x i * (∑ j ∈ L, (∑ p ∈ S, w i p * w j p) * x j) =
        ∑ p ∈ S, (x i * w i p) * c p := by
    simp_rw [sum_mul]
    rw [sum_comm,mul_sum]
    apply sum_congr rfl
    intro p _
    unfold c
    rw [mul_sum,mul_sum]
    exact sum_congr rfl fun j _ => by ring
  simp_rw [one]
  rw [sum_comm]
  apply sum_congr rfl
  intro p _
  rw [← sum_mul,pow_two]

def hit (N : ℕ) (i : Label) (p : Point) : ℝ := hits N i p

theorem read_class (hp : p ∈ cells N R) (x : Label → ℝ) (a : Kind) :
    (∑ u ∈ R a, x (a,u) * hit N (a,u) p) = expand R x a (atLine N a p) := by
  have m := kept hp a
  rw [sum_eq_single_of_mem (atLine N a p) m]
  · rw [expand,ite_eq_left m]
    simp [hit,hits,atLine]
  · intro u _ ne
    unfold atLine at ne
    simp [hit,hits,Ne.symm ne]

theorem read_cell (hp : p ∈ cells N R) (x : Label → ℝ) :
    let y := expand R x
    (∑ i ∈ labels R, x i * hit N i p) =
      y row (atLine N row p) + y col (atLine N col p) +
      y plus (atLine N plus p) + y minus (atLine N minus p) := by
  rw [class_sum R (fun i => x i * hit N i p)]
  simp only [read_class hp x]

theorem matrix_eq (n h : ℕ) (R : Keep) (i j : Label) :
    matrix n h R i j = (∑ p ∈ cells (n+h) R, hit (n+h) i p * hit (n+h) j p) -
      (cross Prod.fst i.1 j : ℝ) := by
  simp only [matrix,gram,TorusBox15.dot,TorusBox15.total,sum_map_toList,Int.cast_sub,
    Int.cast_sum,Int.cast_mul,hit,Nat.cast_add]

theorem form_expand (bal : Balanced n k h R) (x : Label → ℝ) :
    (∑ i ∈ labels R, x i * ∑ j ∈ labels R, matrix n h R i j * x j) =
      Links168.form (n+h) R (expand R x) := by
  simp_rw [matrix_eq,sub_mul,sum_sub_distrib,mul_sub,sum_sub_distrib]
  rw [gram_exchange,cross_expand bal x]
  unfold Links168.form
  congr 1
  apply sum_congr rfl
  intro p hp
  rw [read_cell hp]

/-- The only geometric input needed to pass the margin to the retained Gram matrix. -/
theorem margin_of_links (bal : Balanced n k h R)
    (bound : ∀ y : Vec, ZeroOut R y →
      59 * (n:ℝ) * mass4 (n+h) y ≤ 16000000 * Links168.form (n+h) R y) :
    Margin n h R := by
  intro x
  rw [form_expand bal x,← norm_expand bal x]
  exact bound (expand R x) (zero_out R x)

#print axioms gram_exchange
#print axioms read_cell
#print axioms matrix_eq
#print axioms form_expand
#print axioms margin_of_links
end
end Queens.Inverse168
