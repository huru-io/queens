import Queens.Bounds.ThresholdFractional

namespace Queens.UpperDraft

open ThresholdFractional ThresholdAssembly ThresholdBound

/-- Uniform fractional extension at all cardinalities up to k,
    represented by positive common denominators. -/
def Guaranteed (n k : Nat) :=
  ∀ qs : Clues, Residual.Valid n qs → (qs.map Prod.fst).Nodup →
    qs.length ≤ k → Fractional n qs

/-- Integer comparison equivalent to k < α N + 52.
    This transports the least blocker bound as in ThresholdAssembly.sharp_upper. -/
theorem fractional_upper {n k : Nat} (large : 441 ≤ n) (guarantee : Guaranteed n k) :
    (k : Int)-52 < 0 ∨
      (0 ≤ old n - 3*((k:Int)-52) ∧ 0 < F (old n) ((k:Int)-52)) := by
  obtain ⟨qs,block,gap⟩ := least_fractional large
  have lt : k < qs.length := Nat.lt_of_not_ge (fun le =>
    block.residual (guarantee _ block.ordinary.1 block.ordinary.2.1 le))
  by_cases e : (k:Int)-52 < 0
  · exact .inl e
  rcases gap with small | ⟨safe,pos⟩
  · omega
  have le : (k:Int)-52 ≤ (qs.length:Int)-53 := by omega
  have sq := Int.mul_le_mul le le (by omega) (by omega)
  have le' : old n - 3*((qs.length:Int)-53) ≤ old n - 3*((k:Int)-52) := by omega
  have sq' := Int.mul_le_mul le' le' (by omega) (by omega)
  refine .inr ⟨by omega,?_⟩
  unfold F at *
  simp only [Int.pow_succ,Int.pow_zero,Int.one_mul] at pos ⊢
  omega

theorem decimal_upper {n k : Nat} (large : 1520000 ≤ n) (guarantee : Guaranteed n k) :
    250 * (k+1) < 53 * n := by
  obtain ⟨block,small⟩ := obstruction_fractional large
  have lt : k < (construction n).length := Nat.lt_of_not_ge (fun le =>
    block.residual (guarantee _ block.ordinary.1 block.ordinary.2.1 le))
  omega

#print axioms ThresholdProduct.coprime_formula
#print axioms ThresholdBound.explicit_bound
#print axioms ThresholdAssembly.sharp_upper
#print axioms ThresholdAssembly.obstruction
#print axioms ThresholdFractional.necessary_fractional
#print axioms ThresholdFractional.least_fractional
#print axioms ThresholdFractional.explicit_fractional
#print axioms ThresholdFractional.obstruction_fractional
#print axioms fractional_upper
#print axioms decimal_upper
end Queens.UpperDraft
