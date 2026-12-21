import Queens.Bounds.ThresholdAssemblyFold

namespace Queens.ThresholdAssembly
open ThresholdProduct

variable {n N m t h : Nat} {f p : Board}

theorem whole_upper (sol : Solution n f) (N t h : Nat) :
    total n (bill N t h f) ≤
      2 * total n (axis N t h) + 4*(h:Int)*h := by
  have dm : ∀ i ∈ indices n, ∀ j ∈ indices n, i ≠ j → i-f i ≠ j-f j := by
    intro i hi j hj ne
    obtain ⟨li,ui⟩ := mem_indices.mp hi
    obtain ⟨lj,uj⟩ := mem_indices.mp hj
    exact (sol.2 i j li ui lj uj ne).2.2
  have dp : ∀ i ∈ indices n, ∀ j ∈ indices n, i ≠ j →
      i+f i-((N:Int)-1) ≠ j+f j-((N:Int)-1) := by
    intro i hi j hj ne
    obtain ⟨li,ui⟩ := mem_indices.mp hi
    obtain ⟨lj,uj⟩ := mem_indices.mp hj
    have := (sol.2 i j li ui lj uj ne).2.1
    omega
  have d := tent_bound h (f := fun i => i-f i) dm
  have a := tent_bound h (f := fun i => i+f i-((N:Int)-1)) dp
  unfold bill
  rw [sum_add,sum_add,sum_add,columns sol]
  grind

theorem middle_le (g : Board) (nonneg : ∀ i, 0 ≤ g i) (fits : t+m ≤ n) :
    total m (fun i => g (t+i)) ≤ total n g := by
  have e := total_append (t+m) (n-(t+m)) g
  rw [Nat.add_sub_of_le fits,total_append] at e
  have l := sum_nonneg (n := t) (f := g) (fun i _ => nonneg i)
  have r := sum_nonneg (n := n-(t+m)) (f := fun i => g (↑(t+m)+i))
    (fun i _ => nonneg _)
  omega

theorem diag_lower (m : Nat) (p : Board) (h : Nat) :
    4*(m:Int)*h - 2 * energy m p ≤
    total m (fun i => tent h (minus p i) + tent h (plus m p i)) := by
  have e := total_linear m (fun i => mag (minus p i)) (fun i => mag (plus m p i))
    (-2) (-2) (4*h)
  have le := mono (n := m)
    (f := fun i => -2 * mag (minus p i) + -2 * mag (plus m p i) + 4*h)
    (g := fun i => tent h (minus p i) + tent h (plus m p i)) (by
      intro i _
      unfold tent
      omega)
  rw [e] at le
  unfold energy
  grind

theorem middle_lower (sol : Solution m p)
    (center : N = t + m + t)
    (embedded : ∀ i ∈ indices m, f (t+i) = t+p i) (h : Nat) :
    2 * total m (fun i => axis N t h (t+i)) + 4*(m:Int)*h - 2 * energy m p ≤
    total m (fun i => bill N t h f (t+i)) := by
  let a := fun i => axis N t h (t+i)
  have e : total m (fun i => bill N t h f (t+i)) =
      total m (fun i => (a i + a (p i)) + (tent h (minus p i) + tent h (plus m p i))) := by
    apply total_congr
    intro i hi
    unfold bill a minus plus
    rw [embedded i hi, show (t:Int)+i-(t+p i) = i-p i by omega,
      show (t:Int)+i+(t+p i)-(N-1) = i+p i-(m-1) by omega, Int.add_assoc]
  rw [e,sum_add,sum_add,columns sol]
  have bound := diag_lower m p h
  unfold a
  omega

/-- Any completed board containing the translated middle solution satisfies
    a nonnegative half-total. No hypothesis on the product construction is used. -/
theorem necessary (sol : Solution n f) (block : Solution m p)
    (center : N = t + m + t) (fits : N ≤ n)
    (embedded : ∀ i ∈ indices m, f (t+i) = t+p i) (h : Nat) :
    0 ≤ (t:Int)*t - (t:Int)%2 - 2*(h:Int)*t + 2*(h:Int)*h -
      2*(m:Int)*h + energy m p + ((n:Int)-N)*h := by
  have lower := middle_lower block center embedded h
  have mid := middle_le (bill N t h f) (bill_nonneg N t h (by omega) f)
    (show t+m ≤ n by omega)
  have upper := whole_upper sol N t h
  rw [axis_sum n N m t h center fits] at upper
  grind

#print axioms necessary

end Queens.ThresholdAssembly
