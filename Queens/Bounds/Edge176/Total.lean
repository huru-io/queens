import Queens.Bounds.Edge176.Regroup

namespace Queens.Edge176
open Finset Links168 Audit168 Torus21 Torus21.Kind
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def sameBill (δ : ℝ) (D : Keep) (y : Vec) (a b c : Kind) (j : ℤ) (N : ℕ) [NeZero N] :=
  ∑ k ∈ univ.erase (0:ZMod N), cut δ D c ((j : ZMod N)*k)*((X N y a k)^2 + (X N y b k)^2)

theorem same (δ : ℝ) (hi : δ ≤ 1) (N : ℕ) [NeZero N] (D : Keep) (y : Vec)
    (a b c : Kind) (j : ℤ) :
    sameBill δ D y a b c j N ≤ flux δ N D y a b c 1 j := by
  unfold sameBill flux
  apply sum_le_sum
  intro k _
  simp only [Int.cast_one,one_mul,term,cut]
  exact le_add_of_nonneg_right (mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _))

set_option maxHeartbeats 1000000 in
theorem accounting (δ : ℝ) (D : Keep) (h : G) (y : Vec) :
    account δ D h y row + account δ D h y col + account δ D h y plus + account δ D h y minus =
      mixedBill δ D h y row plus col minus + mixedBill δ D h y row minus col plus +
      mixedBill δ D h y col plus row minus + mixedBill δ D h y col minus row plus +
      sameBill δ D y row col plus 1 N + sameBill δ D y row col minus 1 N +
      sameBill δ D y plus minus row 2 N + sameBill δ D y plus minus col 2 N := by
  unfold account mixedBill sameBill
  simp only [← sum_add_distrib]
  apply sum_congr rfl
  intro k _
  simp only [payment,Int.cast_one,one_mul,Int.cast_ofNat]
  ring

theorem regroup (δ : ℝ) (hi : δ ≤ 1) (D : Keep) (h : G) (inv : 2*h=1) (y : Vec) :
    account δ D h y row + account δ D h y col + account δ D h y plus + account δ D h y minus ≤
      twelve δ N D y := by
  rw [accounting]
  unfold twelve
  linarith only [
    mixed δ hi D h inv y row plus col minus, mixed δ hi D h inv y row minus col plus,
    mixed δ hi D h inv y col plus row minus, mixed δ hi D h inv y col minus row plus,
    same δ hi N D y row col plus 1,same δ hi N D y row col minus 1,
    same δ hi N D y plus minus row 2,same δ hi N D y plus minus col 2]

theorem total (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {R D : Keep} {q : ℕ}
    (odd : Odd (N:ℤ)) (h : G) (inv : 2*h=1) (y : Vec) (sub : ∀ t, D t ⊆ axis N \ R t)
    (card : ∀ t, #(D t) = q) (nz : 0 < q) :
    (q:ℝ) * (account δ D h y row + account δ D h y col +
      account δ D h y plus + account δ D h y minus) ≤ (N:ℝ) * charges N R y :=
  (mul_le_mul_of_nonneg_left (regroup δ hi D h inv y) (Nat.cast_nonneg q)).trans
    (payable δ lo hi odd y sub card nz)

theorem of_lines (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {R D : Keep} {q : ℕ}
    (odd : Odd (N:ℤ)) (h : G) (inv : 2*h=1) (y : Vec) (sub : ∀ t, D t ⊆ axis N \ R t)
    (card : ∀ t, #(D t) = q) (nz : 0 < q) (β : ℝ)
    (bill : ∀ a, β*N*norm2 N y a ≤ account δ D h y a) :
    β*q*mass4 N y ≤ charges N R y := by
  have b := add_le_add (add_le_add (add_le_add (bill row) (bill col)) (bill plus)) (bill minus)
  have t := (mul_le_mul_of_nonneg_left b (Nat.cast_nonneg q)).trans
    (total δ lo hi odd h inv y sub card nz)
  apply (mul_le_mul_iff_right₀ (show 0 < (N:ℝ) by exact_mod_cast NeZero.pos N)).mp
  unfold mass4
  linarith only [t]

#print axioms accounting
#print axioms regroup
#print axioms total
#print axioms of_lines
end
end Queens.Edge176
