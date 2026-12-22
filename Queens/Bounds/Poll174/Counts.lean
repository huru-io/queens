import Queens.Bounds.Endpoint168.Link
import Mathlib.Data.Finset.Card

namespace Queens.Poll174
open Finset
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def rep (A B : Finset G) (x : G) : ℕ :=
  ∑ a ∈ A, if x-a ∈ B then 1 else 0

def clip (A B : Finset G) (t : ℕ) : ℕ :=
  ∑ x, min t (rep A B x)

omit [NeZero N] in
theorem exchange (A B : Finset G) (x : G) : rep A B x = rep B A x := by
  have eq (a : G) : (if x-a ∈ B then 1 else 0 : ℕ) =
      ∑ b ∈ B, if a+b=x then 1 else 0 := by
    simp only [show ∀ b, a+b=x ↔ b=x-a from fun b => by
      rw [eq_sub_iff_add_eq,add_comm a b]]
    simp
  unfold rep
  rw [sum_congr rfl (fun a _ => eq a),sum_comm]
  apply sum_congr rfl
  intro b _
  simp only [show ∀ a, a+b=x ↔ a=x-b from fun a => by rw [eq_sub_iff_add_eq]]
  simp

omit [NeZero N] in
theorem bound (A B : Finset G) (x : G) : rep A B x ≤ B.card := by
  rw [exchange]
  exact (sum_le_sum (s:=B) (g:=fun _ => 1) (fun _ _ => by split <;> omega)).trans (by simp)

theorem total (A B : Finset G) : (∑ x, rep A B x) = A.card * B.card := by
  unfold rep
  rw [sum_comm]
  have p (a : G) : (∑ x, if x-a ∈ B then 1 else 0 : ℕ) = B.card := by
    have eq := Endpoint168.translate (fun y => (if y ∈ B then 1 else 0 : ℝ)) (-a)
    simp only [← sub_eq_add_neg] at eq
    have u : (∑ y : G, if y ∈ B then 1 else 0 : ℝ) = B.card := by simp
    exact_mod_cast eq.trans u
  simp_rw [p]
  simp

theorem shift (A B : Finset G) (t : ℕ) (e : G) :
    clip A (B.image (fun b => b+e)) t = clip A B t := by
  have p (x : G) : rep A (B.image (fun b => b+e)) (x+e) = rep A B x := by
    apply sum_congr rfl
    intro a _
    simp [show x+e-a = x-a+e by abel]
  unfold clip
  rw [← Equiv.sum_comp (Equiv.addRight e) (fun x => min t (rep A (B.image (fun b => b+e)) x))]
  exact sum_congr rfl (fun x _ => congrArg (min t) (p x))

omit [NeZero N] in
theorem split (A B : Finset G) (x : G) :
    rep A B x = rep (A ∪ B) (A ∩ B) x + rep (A \ B) (B \ A) x := by
  have add (U V W : Finset G) (d : Disjoint U V) :
      rep (U ∪ V) W x = rep U W x + rep V W x := sum_union d
  have add' (U V W : Finset G) (d : Disjoint U V) :
      rep W (U ∪ V) x = rep W U x + rep W V x := by
    rw [exchange,add U V W d,exchange U W,exchange V W]
  let I := A ∩ B
  let C := A \ B
  let D := B \ A
  have a : C ∪ I = A := by ext z;simp [C,I];tauto
  have b : D ∪ I = B := by ext z;simp [D,I];tauto
  have u : A ∪ D = A ∪ B := by ext z;simp [D]
  have c : Disjoint C I := by simp [disjoint_left,C,I];grind
  have d : Disjoint D I := by simp [disjoint_left,D,I];grind
  have e : Disjoint A D := by simp [disjoint_left,D];grind
  have v := add' D I A d
  rw [b] at v
  have w := add C I D c
  rw [a] at w
  have y := add A D I e
  rw [u] at y
  rw [v,w,y,exchange I D]
  change _ = _ + rep C D x
  omega

#print axioms split
#print axioms total
#print axioms shift
end Queens.Poll174
