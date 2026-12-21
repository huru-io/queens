import Queens.Bounds.ThresholdFractionalCost

namespace Queens.ThresholdFractional
open ThresholdProduct ThresholdAssembly ThresholdBound

variable {n N m t : Nat} {p : Board}

/-- The necessary half-total for an arbitrary centered block applies at
    every positive integer level. Height h is independent of the denominator. -/
theorem necessary_fractional (block : Solution m p)
    (center : N = t + m + t) (fits : N ≤ n)
    (ok : WithPins n (pins t m p)) (h : Nat) :
    0 ≤ (t:Int)*t - (t:Int)%2 - 2*(h:Int)*t + 2*(h:Int)*h -
      2*(m:Int)*h + energy m p + ((n:Int)-N)*h := by
  obtain ⟨d,pos,xs,full⟩ := ok
  have upper := full_upper full N t h
  have tail (ys : Clues) : 0 ≤ (ys.map (price N t h)).sum := by
    induction ys with
    | nil => exact Int.le_refl _
    | cons y ys ih => exact Int.add_nonneg (price_nonneg N t h y) ih
  rw [List.map_append,List.sum_append,sum_copies] at upper
  have le : (d:Int) * ((pins t m p).map (price N t h)).sum ≤
      (d:Int) * (2 * total n (axis N t h) + 4*(h:Int)*h) :=
    Int.le_trans (Int.le_add_of_nonneg_right (tail xs)) upper
  have axis_bound := Int.le_of_mul_le_mul_left le (by omega)
  rw [axis_sum n N m t h center fits] at axis_bound
  have lower := pinned_lower block center h
  grind

structure FractionalBlocker (n : Nat) (qs : Clues) : Prop where
  ordinary : Blocker n qs
  full : ¬ WithPins n qs
  residual : ¬ Fractional n qs

theorem assemble_fractional {b : Int} (size : Bound n b) :
    FractionalBlocker n (examplePins n b) ∧ ((examplePins n b).length : Int) = 13*b := by
  obtain ⟨ordinary,len⟩ := assemble size
  have none : ¬ WithPins n (examplePins n b) := by
    intro yes
    obtain ⟨pos,res,_⟩ := size.ok
    have cap := size.cap
    have center := size.center
    have height := size.height
    have Nlo : 0 ≤ old n := by omega
    have tlo : 0 ≤ tValue n b := by omega
    have hlo : 0 ≤ hValue n b := by omega
    have fits : (old n).toNat ≤ n := by unfold old; omega
    have eq : (old n).toNat =
        (tValue n b).toNat + 13*b.toNat + (tValue n b).toNat := by omega
    obtain ⟨sol,energyEq⟩ := coprime_formula b.toNat (by omega)
    have cert := necessary_fractional sol eq fits yes (hValue n b).toNat
    have neg := size.negative
    unfold amount tripleHalf at neg
    simp only [Int.toNat_of_nonneg tlo,Int.toNat_of_nonneg hlo,Int.toNat_of_nonneg Nlo,
      Int.natCast_mul,Int.toNat_of_nonneg (show 0 ≤ b by omega)] at cert energyEq
    grind
  exact ⟨⟨ordinary,none,mt (models_agree ordinary.1 ordinary.2.1).mp none⟩,len⟩

theorem explicit_fractional (large : 441 ≤ n) :
    FractionalBlocker n (construction n) ∧
    1520000 * ((construction n).length : Int) < 322187 * old n + 1520000 * 53 :=
  ⟨(assemble_fractional (n := n) (explicit_bound (by omega))).1,(explicit large).2⟩

theorem least_fractional (large : 441 ≤ n) :
    ∃ qs, FractionalBlocker n qs ∧
      (((qs.length : Int)-53 < 0) ∨
        (0 ≤ old n - 3*((qs.length : Int)-53) ∧ 0 < F (old n) ((qs.length : Int)-53))) := by
  obtain ⟨b,hb⟩ := least_exists (N := old n) (by unfold old; omega)
  obtain ⟨no,len⟩ := assemble_fractional (n := n) (least_bound (by omega) hb)
  refine ⟨_,no,?_⟩
  rw [len]
  exact gap (by omega) hb

theorem obstruction_fractional (large : 1520000 ≤ n) :
    FractionalBlocker n (construction n) ∧ 250 * (construction n).length < 53 * n :=
  ⟨(explicit_fractional (n := n) (by omega)).1,(obstruction large).2.2.1⟩

theorem no_level (large : 441 ≤ n) {d : Nat} (pos : 0 < d) (xs : Clues) :
    ¬ Full n d (copies d (construction n) ++ xs) ∧ ¬ Free n d (construction n) xs :=
  ⟨fun h => (explicit_fractional large).1.full ⟨d,pos,xs,h⟩,
   fun h => (explicit_fractional large).1.residual ⟨d,pos,xs,h⟩⟩

#print axioms free_iff
#print axioms models_agree
#print axioms count_bound
#print axioms full_upper
#print axioms necessary_fractional
#print axioms assemble_fractional
#print axioms explicit_fractional
#print axioms least_fractional
#print axioms obstruction_fractional
#print axioms no_level

end Queens.ThresholdFractional
