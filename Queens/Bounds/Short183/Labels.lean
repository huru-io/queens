import Queens.Bounds.Gram181.Square

namespace Queens.Short183
open Finset
abbrev Vec := ℤ × ℤ × ℤ × ℤ
def size (v : Vec) : ℕ :=
  v.1.natAbs + v.2.1.natAbs + v.2.2.1.natAbs + v.2.2.2.natAbs
def lab : ℕ → Vec
  | 0 => (1,0,0,0)
  | 1 => (0,1,0,0)
  | 2 => (0,0,1,0)
  | 3 => (0,0,0,1)
  | 4 => (2,0,0,0)
  | 5 => (0,2,0,0)
  | 6 => (0,0,2,0)
  | 7 => (0,0,0,2)
  | 8 => (1,1,0,0)
  | 9 => (1,-1,0,0)
  | 10 => (1,0,1,0)
  | 11 => (1,0,-1,0)
  | 12 => (1,0,0,1)
  | 13 => (1,0,0,-1)
  | 14 => (0,1,1,0)
  | 15 => (0,1,-1,0)
  | 16 => (0,1,0,1)
  | 17 => (0,1,0,-1)
  | 18 => (0,0,1,1)
  | _ => (0,0,1,-1)

set_option maxHeartbeats 6000000 in
theorem checkLab : ∀ i : Fin 20, lab i ≠ 0 ∧ size (lab i) ≤ 2 ∧
    ∀ j : Fin 20, lab i = lab j ∨ lab i = -lab j → i=j := by decide +kernel

variable {N : ℕ}
local notation "G" => ZMod N

def val (a b c d : G) (v : Vec) : G :=
  (v.1:G)*a + (v.2.1:G)*b + (v.2.2.1:G)*c + (v.2.2.2:G)*d

theorem sep (a b c d : G)
    (free : ∀ v : Vec, v ≠ 0 → size v ≤ 4 → val a b c d v ≠ 0) :
    (∀ i ∈ range 20, val a b c d (lab i) ≠ 0) ∧
    ∀ i ∈ range 20, ∀ j ∈ range 20, val a b c d (lab i) = val a b c d (lab j) ∨
      val a b c d (lab i) = -val a b c d (lab j) → i=j := by
  constructor
  · intro i hi
    have h := checkLab ⟨i,mem_range.mp hi⟩
    exact free _ h.1 (h.2.1.trans (by decide))
  intro i hi j hj e
  have p := checkLab ⟨i,mem_range.mp hi⟩
  have q := checkLab ⟨j,mem_range.mp hj⟩
  have same (h : lab i = lab j ∨ lab i = -lab j) : i=j :=
    congrArg Fin.val (p.2.2 ⟨j,mem_range.mp hj⟩ h)
  have small (x y : Vec) (hx : size x ≤ 2) (hy : size y ≤ 2) : size (x-y) ≤ 4 ∧ size (x+y) ≤ 4 := by
    have plus (z : Vec) (hz : size z ≤ 2) : size (x+z) ≤ 4 := by
      unfold size at hx hz ⊢
      simp only [Prod.fst_add,Prod.snd_add]
      have e := Int.natAbs_add_le x.1 z.1
      have f := Int.natAbs_add_le x.2.1 z.2.1
      have g := Int.natAbs_add_le x.2.2.1 z.2.2.1
      have h := Int.natAbs_add_le x.2.2.2 z.2.2.2
      exact le_trans (add_le_add (add_le_add (add_le_add e f) g) h) (by omega)
    rw [sub_eq_add_neg]
    exact ⟨plus (-y) (by simpa [size] using hy),plus y hy⟩
  by_contra ne
  rcases e with e|e
  · apply free (lab i - lab j) (fun h => ne (same (.inl (sub_eq_zero.mp h)))) (small _ _ p.2.1 q.2.1).1
    rw [show val a b c d (lab i - lab j) = val a b c d (lab i) - val a b c d (lab j) by
      simp [val]; ring,e,sub_self]
  · apply free (lab i + lab j) (fun h => ne (same (.inr (eq_neg_of_add_eq_zero_left h)))) (small _ _ p.2.1 q.2.1).2
    rw [show val a b c d (lab i + lab j) = val a b c d (lab i) + val a b c d (lab j) by
      simp [val]; ring,e,neg_add_cancel]

#print axioms checkLab
#print axioms sep
end Queens.Short183
