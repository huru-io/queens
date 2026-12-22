import Queens.Bounds.Endpoint168.Bundle
import Queens.Bounds.Audit168.Padding
import Mathlib.Data.Fin.Tuple.Basic
import Mathlib.Algebra.BigOperators.Fin

namespace Queens.Links168
open Finset Torus21 Torus21.Kind Audit168 Endpoint168
noncomputable section

variable {N n k h : ℕ} {R : Keep} {a b c : Kind}

/-- Each two distinct line coordinates index the full grid exactly once. -/
theorem split_grid (odd : Odd (N:ℤ)) (ne : a ≠ b) (F : ℤ → ℤ → ℝ) :
    (∑ p ∈ grid N, F (atLine N a p) (atLine N b p)) =
      ∑ u ∈ axis N, ∑ v ∈ axis N, F u v := by
  let H := fun p => (atLine N a p,atLine N b p)
  have inj : Set.InjOn H (grid N) := by
    intro p hp q hq eq
    exact separate odd hp hq ne (congrArg Prod.fst eq) (congrArg Prod.snd eq)
  have full : (grid N).image H = grid N := by
    apply eq_of_subset_of_card_le
    · intro t ht
      obtain ⟨p,hp,rfl⟩ := mem_image.mp ht
      exact mem_product.mpr ⟨inside hp a, inside hp b⟩
    · rw [card_image_of_injOn inj]
  calc
    _ = ∑ t ∈ (grid N).image H, F t.1 t.2 := (sum_image inj).symm
    _ = _ := by rw [full]; exact sum_product _ _ _

abbrev Vec := Kind → ℤ → ℝ

def ZeroOut (R : Keep) (y : Vec) := ∀ i u, u ∉ R i → y i u = 0

def norm2 (N : ℕ) (y : Vec) (a : Kind) := ∑ u ∈ axis N, (y a u)^2

def mass4 (N : ℕ) (y : Vec) :=
  norm2 N y row + norm2 N y col + norm2 N y plus + norm2 N y minus

def edge (N : ℕ) (R : Keep) (y : Vec) (a b c : Kind) (p : Point) : ℝ :=
  if atLine N c p ∈ R c then 0 else (y a (atLine N a p) - y b (atLine N b p))^2

def loss (N : ℕ) (R : Keep) (y : Vec) (a b c : Kind) :=
  ∑ p ∈ grid N, edge N R y a b c p

theorem deleted (bal : Balanced n k h R) (a : Kind) :
    k ≤ #(axis (n+h) \ R a) ∧ #(axis (n+h) \ R a) ≤
      (if a = row ∨ a = col then k+h else k) := by
  rw [card_sdiff_of_subset (bal.sub a), card_axis]
  have L := bal.size a
  cases a <;> simp [size] at L ⊢ <;> omega


end
end Queens.Links168
