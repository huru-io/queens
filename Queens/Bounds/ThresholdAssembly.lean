import Queens.Bounds.ThresholdAssemblyCenter

namespace Queens.ThresholdAssembly
open ThresholdProduct ThresholdBound Residual

def pins (t m : Nat) (p : Board) : Clues :=
  (indices m).map (fun i => ((t:Int)+i,(t:Int)+p i))

theorem lookup {xs : List Int} (t : Nat) (p : Board) {i : Int} (mem : i ∈ xs) :
    (xs.map (fun j => ((t:Int)+j,(t:Int)+p j))).lookup ((t:Int)+i) = some ((t:Int)+p i) := by
  induction xs with
  | nil => simp at mem
  | cons a as ih =>
    by_cases e : i = a
    · subst i
      simp
    · have ne : (((t:Int)+i) == ((t:Int)+a)) = false := by
        apply Bool.eq_false_iff.mpr
        intro h
        have g := beq_iff_eq.mp h
        omega
      simp [List.lookup,ne,ih ((List.mem_cons.mp mem).resolve_left e)]

theorem placed {m t n : Nat} {p : Board} (block : Solution m p) (fits : t+m ≤ n) :
    Valid n (pins t m p) ∧ ((pins t m p).map Prod.fst).Nodup ∧
    (pins t m p).length = m := by
  obtain ⟨bounds,safe⟩ := translated block fits
  refine ⟨⟨?_,?_⟩,?_,by simp [pins,indices]⟩
  · intro q hq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    exact ⟨(bounds i hi).1,(bounds i hi).2,lookup t p hi⟩
  · intro q hq r hr neq
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp hq
    obtain ⟨j,hj,rfl⟩ := List.mem_map.mp hr
    exact safe i hi j hj (by intro h; subst i; exact neq rfl)
  · simp only [pins,List.map_map,Function.comp_def]
    apply nd_map
    intro i _ j _ ne
    omega

theorem pinned {m t n : Nat} {p f : Board} (complete : Completes n (pins t m p) f) :
    ∀ i ∈ indices m, f (t+i) = t+p i :=
  fun i hi => (complete.2 _ (List.mem_map.mpr ⟨i,hi,rfl⟩)).2.2

def Blocker (n : Nat) (qs : Clues) :=
  Valid n qs ∧ (qs.map Prod.fst).Nodup ∧ ¬ ∃ f, Completes n qs f

def pattern (b : Nat) := product b coarse (line b 1)

def examplePins (n : Nat) (b : Int) :=
  pins (tValue n b).toNat (13*b.toNat) (pattern b.toNat)

theorem assemble {n : Nat} {b : Int} (size : Bound n b) :
    Blocker n (examplePins n b) ∧ ((examplePins n b).length : Int) = 13*b := by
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
  have mod6 : b.toNat%6 = 1 ∨ b.toNat%6 = 5 := by omega
  obtain ⟨sol,energyEq⟩ := coprime_formula b.toNat mod6
  obtain ⟨valid,distinct,len⟩ := placed sol
    (show (tValue n b).toNat + 13*b.toNat ≤ n by omega)
  unfold examplePins pattern
  refine ⟨⟨valid,distinct,?_⟩,by rw [len]; omega⟩
  rintro ⟨f,yes⟩
  have cert := necessary yes.1 sol eq fits (pinned yes) (hValue n b).toNat
  have neg := size.negative
  unfold amount tripleHalf at neg
  simp only [Int.toNat_of_nonneg tlo,Int.toNat_of_nonneg hlo,Int.toNat_of_nonneg Nlo,
    Int.natCast_mul,Int.toNat_of_nonneg (show 0 ≤ b by omega)] at cert energyEq
  grind

/-- A fixed, executable counterexample formula for every n from 441 on. -/
def construction (n : Nat) := examplePins n (choose (old n))

theorem explicit {n : Nat} (large : 441 ≤ n) :
    Blocker n (construction n) ∧
    1520000 * ((construction n).length : Int) < 322187 * old n + 1520000 * 53 := by
  have bd := explicit_bound (n := n) (by omega)
  obtain ⟨no,len⟩ := assemble bd
  exact ⟨no,by unfold construction; rw [len]; exact bd.rational⟩

/-- The square-root-free bound for the sharper, least admissible size. -/
theorem least_construction {n : Nat} (large : 441 ≤ n) :
    ∃ qs, Blocker n qs ∧
      (((qs.length : Int)-53 < 0) ∨
        (0 ≤ old n - 3*((qs.length : Int)-53) ∧ 0 < F (old n) ((qs.length : Int)-53))) := by
  obtain ⟨b,hb⟩ := least_exists (N := old n) (by unfold old; omega)
  obtain ⟨no,len⟩ := assemble (n := n) (least_bound (by omega) hb)
  refine ⟨_,no,?_⟩
  rw [len]
  exact gap (by omega) hb

/-- The proposed 0.212 obstruction, stated with integer arithmetic. -/
theorem obstruction {n : Nat} (large : 1520000 ≤ n) :
    Valid n (construction n) ∧ ((construction n).map Prod.fst).Nodup ∧
    250 * (construction n).length < 53 * n ∧
    ¬ ∃ f, Completes n (construction n) f := by
  have bd := explicit_bound (n := n) (by omega)
  obtain ⟨⟨valid,nd,no⟩,len⟩ := assemble bd
  have decimal := bd.decimal (by omega)
  refine ⟨valid,nd,?_,no⟩
  unfold construction
  omega

theorem upper {n k : Nat} (large : 1520000 ≤ n)
    (guarantee : Threshold25.Guaranteed n k) :
    250 * (k+1) < 53 * n := by
  obtain ⟨valid,nd,small,no⟩ := obstruction large
  have lt : k < (construction n).length := Nat.lt_of_not_ge (fun le =>
    no (guarantee _ valid nd le))
  omega

theorem guaranteed_size {n k : Nat} (large : 441 ≤ n)
    (guarantee : Threshold25.Guaranteed n k) :
    1520000 * (k : Int) < 322187 * old n + 1520000 * 52 := by
  obtain ⟨⟨valid,nd,no⟩,small⟩ := explicit large
  have lt : k < (construction n).length := Nat.lt_of_not_ge (fun le =>
    no (guarantee _ valid nd le))
  omega

/-- Equivalent to k < α N + 52 with α = 1 / (3 + √(1496/507)).
    For k ≥ 52 the two conditions allow squaring both sides safely. -/
theorem sharp_upper {n k : Nat} (large : 441 ≤ n)
    (guarantee : Threshold25.Guaranteed n k) :
    (k : Int)-52 < 0 ∨
      (0 ≤ old n - 3*((k:Int)-52) ∧ 0 < F (old n) ((k:Int)-52)) := by
  obtain ⟨qs,⟨valid,nd,no⟩,gap⟩ := least_construction large
  have lt : k < qs.length := Nat.lt_of_not_ge (fun le => no (guarantee _ valid nd le))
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

example : (construction 441).length = 143 := by decide +kernel
example : (construction 442).length = 143 := by decide +kernel

#print axioms sharp_upper
#print axioms placed
#print axioms assemble
#print axioms explicit
#print axioms least_construction
#print axioms obstruction
#print axioms upper
#print axioms guaranteed_size

end Queens.ThresholdAssembly
