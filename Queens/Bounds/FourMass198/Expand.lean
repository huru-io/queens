import Queens.Bounds.FourMass198.Cost
import Queens.Bounds.FourMass198.Count

namespace Queens.FourMass198
open Score198

private def same (x y : ℕ) := if x = y then 1 else 0

private theorem compareNe (x y : ℕ) (h : x ≠ y) : same x y = 0 := ite_eq_right h

private theorem compareEq (x y : ℕ) (p : Prop) [Decidable p] (h : x = y ↔ p) :
    same x y = if p then 1 else 0 := by simp only [same,h]

private theorem countHead (x y : ℕ) (l : List ℕ) :
    (y::l).count x = same x y + l.count x := by
  by_cases h : y=x
  · subst y; simp [same,add_comm]
  · simp [same,h,Ne.symm h]

private theorem threeHits (p : Prop) [Decidable p] :
    (if p then 3 else 0 : ℕ) = 3*(if p then 1 else 0) := by split <;> decide

-- Each nonzero contribution is reduced to one of the equations in tally.
-- The unfolding below checks all 120 unordered pairs including the zero contributions.
set_option maxHeartbeats 5000000 in
set_option maxRecDepth 8192 in
theorem expand (a b c d : ℕ) (ha : 0<a) (ab : a<b) (bc : b<c) (cd : c<d) :
    collisions (slots a b c d) = tally a b c d := by
  simp only [slots,collisions,countHead,List.count_nil,tally,threeHits]
  simp only [
    compareNe a b (by omega),
    compareNe a c (by omega),
    compareNe a d (by omega),
    compareNe a (a+b) (by omega),
    compareEq a (b-a) (2*a = b) (by omega),
    compareNe a (a+c) (by omega),
    compareEq a (c-a) (2*a = c) (by omega),
    compareNe a (a+d) (by omega),
    compareEq a (d-a) (2*a = d) (by omega),
    compareNe a (b+c) (by omega),
    compareEq a (c-b) (a+b = c) (by omega),
    compareNe a (b+d) (by omega),
    compareEq a (d-b) (a+b = d) (by omega),
    compareNe a (c+d) (by omega),
    compareEq a (d-c) (a+c = d) (by omega),
    compareNe b c (by omega),
    compareNe b d (by omega),
    compareNe b (a+b) (by omega),
    compareNe b (b-a) (by omega),
    compareNe b (a+c) (by omega),
    compareEq b (c-a) (a+b = c) (by omega),
    compareNe b (a+d) (by omega),
    compareEq b (d-a) (a+b = d) (by omega),
    compareNe b (b+c) (by omega),
    compareEq b (c-b) (2*b = c) (by omega),
    compareNe b (b+d) (by omega),
    compareEq b (d-b) (2*b = d) (by omega),
    compareNe b (c+d) (by omega),
    compareEq b (d-c) (b+c = d) (by omega),
    compareNe c d (by omega),
    compareEq c (a+b) (a+b = c) (by omega),
    compareNe c (b-a) (by omega),
    compareNe c (a+c) (by omega),
    compareNe c (c-a) (by omega),
    compareNe c (a+d) (by omega),
    compareEq c (d-a) (a+c = d) (by omega),
    compareNe c (b+c) (by omega),
    compareNe c (c-b) (by omega),
    compareNe c (b+d) (by omega),
    compareEq c (d-b) (b+c = d) (by omega),
    compareNe c (c+d) (by omega),
    compareEq c (d-c) (2*c = d) (by omega),
    compareEq d (a+b) (a+b = d) (by omega),
    compareNe d (b-a) (by omega),
    compareEq d (a+c) (a+c = d) (by omega),
    compareNe d (c-a) (by omega),
    compareNe d (a+d) (by omega),
    compareNe d (d-a) (by omega),
    compareEq d (b+c) (b+c = d) (by omega),
    compareNe d (c-b) (by omega),
    compareNe d (b+d) (by omega),
    compareNe d (d-b) (by omega),
    compareNe d (c+d) (by omega),
    compareNe d (d-c) (by omega),
    compareNe (a+b) (b-a) (by omega),
    compareNe (a+b) (a+c) (by omega),
    compareEq (a+b) (c-a) (2*a+b = c) (by omega),
    compareNe (a+b) (a+d) (by omega),
    compareEq (a+b) (d-a) (2*a+b = d) (by omega),
    compareNe (a+b) (b+c) (by omega),
    compareEq (a+b) (c-b) (a+2*b = c) (by omega),
    compareNe (a+b) (b+d) (by omega),
    compareEq (a+b) (d-b) (a+2*b = d) (by omega),
    compareNe (a+b) (c+d) (by omega),
    compareEq (a+b) (d-c) (a+b+c = d) (by omega),
    compareNe (b-a) (a+c) (by omega),
    compareNe (b-a) (c-a) (by omega),
    compareNe (b-a) (a+d) (by omega),
    compareNe (b-a) (d-a) (by omega),
    compareNe (b-a) (b+c) (by omega),
    compareEq (b-a) (c-b) (a+c = 2*b) (by omega),
    compareNe (b-a) (b+d) (by omega),
    compareEq (b-a) (d-b) (a+d = 2*b) (by omega),
    compareNe (b-a) (c+d) (by omega),
    compareEq (b-a) (d-c) (a+d = b+c) (by omega),
    compareNe (a+c) (c-a) (by omega),
    compareNe (a+c) (a+d) (by omega),
    compareEq (a+c) (d-a) (2*a+c = d) (by omega),
    compareNe (a+c) (b+c) (by omega),
    compareNe (a+c) (c-b) (by omega),
    compareNe (a+c) (b+d) (by omega),
    compareEq (a+c) (d-b) (a+b+c = d) (by omega),
    compareNe (a+c) (c+d) (by omega),
    compareEq (a+c) (d-c) (a+2*c = d) (by omega),
    compareNe (c-a) (a+d) (by omega),
    compareNe (c-a) (d-a) (by omega),
    compareNe (c-a) (b+c) (by omega),
    compareNe (c-a) (c-b) (by omega),
    compareNe (c-a) (b+d) (by omega),
    compareEq (c-a) (d-b) (a+d = b+c) (by omega),
    compareNe (c-a) (c+d) (by omega),
    compareEq (c-a) (d-c) (a+d = 2*c) (by omega),
    compareNe (a+d) (d-a) (by omega),
    compareEq (a+d) (b+c) (a+d = b+c) (by omega),
    compareNe (a+d) (c-b) (by omega),
    compareNe (a+d) (b+d) (by omega),
    compareNe (a+d) (d-b) (by omega),
    compareNe (a+d) (c+d) (by omega),
    compareNe (a+d) (d-c) (by omega),
    compareEq (d-a) (b+c) (a+b+c = d) (by omega),
    compareNe (d-a) (c-b) (by omega),
    compareNe (d-a) (b+d) (by omega),
    compareNe (d-a) (d-b) (by omega),
    compareNe (d-a) (c+d) (by omega),
    compareNe (d-a) (d-c) (by omega),
    compareNe (b+c) (c-b) (by omega),
    compareNe (b+c) (b+d) (by omega),
    compareEq (b+c) (d-b) (2*b+c = d) (by omega),
    compareNe (b+c) (c+d) (by omega),
    compareEq (b+c) (d-c) (b+2*c = d) (by omega),
    compareNe (c-b) (b+d) (by omega),
    compareNe (c-b) (d-b) (by omega),
    compareNe (c-b) (c+d) (by omega),
    compareEq (c-b) (d-c) (b+d = 2*c) (by omega),
    compareNe (b+d) (d-b) (by omega),
    compareNe (b+d) (c+d) (by omega),
    compareNe (b+d) (d-c) (by omega),
    compareNe (d-b) (c+d) (by omega),
    compareNe (d-b) (d-c) (by omega),
    compareNe (c+d) (d-c) (by omega)]
  ring

#print axioms expand
end Queens.FourMass198
