import Queens.Bounds.SparseOrderCut

namespace Queens.SparseOrderNumbers

open Queens.SparseOrderCut (mass either_side)
open Queens.SparseDescent (total mono constant)

variable {m n p k x : Int}

/-- Number of copies of each rank. All masses are in 10⁻⁷ units. -/
def copies (m : Int) := (m+63)/64
def axis (m x : Int) :=
  478746914*copies m - 63*10000000 ≤ x ∧ x ≤ 478746924*copies m

theorem padding (large : 6300000 ≤ m) :
    0 < copies m ∧ m ≤ 64*copies m ∧ 64*copies m-m ≤ 63 := by
  unfold copies
  omega

/-- A full axis has the inflated coarse weight. Delete at most 63 ghosts. -/
theorem ghosts (large : 6300000 ≤ m) (y : Int) (lost : List Int)
    (low : 478746914 ≤ y) (high : y ≤ 478746924) (count : lost.length ≤ 63)
    (cell : ∀ z ∈ lost, 0 ≤ z ∧ z ≤ 10000000) :
    axis m (copies m*y - lost.sum) := by
  have positive := (padding large).1
  have a := Int.mul_le_mul_of_nonneg_left low (Int.le_of_lt positive)
  have b := Int.mul_le_mul_of_nonneg_left high (Int.le_of_lt positive)
  have c := mono lost (fun _ => 0) (fun z => z) (fun z h => (cell z h).1)
  have d := mono lost (fun z => z) (fun _ => 10000000) (fun z h => (cell z h).2)
  rw [constant] at c d
  have eq : total lost (fun z => z) = lost.sum := by simp [total]
  rw [eq] at c d
  unfold axis
  omega

theorem padded_axis (large : 6300000 ≤ m) (bounds : axis m x) :
    7480420*m-100*m ≤ x ∧ x ≤ 7480420*m+100*m := by
  have := padding large
  unfold axis at bounds
  omega

theorem padded_chain (large : 6300000 ≤ m)
    (chain : x ≤ copies m * 362057600) : x ≤ 5657300*m := by
  have := padding large
  omega

/-- The proposed 8.35 percent rate, first converted to a ratio on residual axes. -/
theorem proposed (rest : m = n-p) (pins : 2000*p ≤ 167*n) :
    1833*(2*p) ≤ 334*m := by omega

theorem proposed_relaxed (rest : m = n-p) (pins : 2000*p ≤ 167*n) (nonneg : 0 ≤ m) :
    100000*(2*p) ≤ 18222*m := by
  have := proposed rest pins
  omega

/-- The same constants permit a slightly larger cut-only ratio. -/
theorem rate (rest : m = n-p) (pins : 17049*p ≤ 1424*n) :
    10000000*(2*p) ≤ 1822720*m := by omega

theorem constants (nonneg : 0 ≤ m) (limit : 10000000*(2*p) ≤ 1822720*m) :
    10000000*(2*p)+100*m ≤ 7480420*m-5657600*m ∧
    (7480420*m-5657600*m)*(7480420*m-5657600*m) ≤
      4200000*((7480420*m-5657600*m-100*m)*m-(2*p)*(5657300*m)) := by
  have old := Int.mul_le_mul_of_nonneg_right limit nonneg
  have sq := Int.mul_nonneg nonneg nonneg
  constructor
  · omega
  · grind

theorem global {D : Type} (large : 6300000 ≤ m) (ds : List D) (f : D → Int)
    (count : (ds.length : Int) ≤ 2*p) (each : ∀ d ∈ ds, f d ≤ copies m * 362057600) :
    total ds f ≤ (2*p)*(5657300*m) := by
  have h := mono ds f (fun _ => 5657300*m) (fun d hd => padded_chain large (each d hd))
  rw [constant] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right count (by omega))

theorem local_charge {D : Type} (ds : List D) (f : D → Int)
    (count : (ds.length : Int) ≤ 2*p) (each : ∀ d ∈ ds, f d ≤ 10000000) :
    total ds f ≤ 10000000*(2*p) := by
  have h := mono ds f (fun _ => 10000000) each
  rw [constant] at h
  omega

theorem rate_835 (rest : m = n-p) (pins : 2000*p ≤ 167*n) (nonneg : 0 ≤ m) :
    10000000*(2*p) ≤ 1822720*m := by
  have := proposed_relaxed rest pins nonneg
  omega

theorem strict_gap (large : 6300000 ≤ m) :
    copies m * 362057600 < 5657600*m := by
  have := padded_chain large (Int.le_refl _)
  omega

/-- Integer cut certificate after the rank matrix is inflated and trimmed.
    The local and global premises concern the actual removed mass f. -/
theorem capacity {R C : Type} (xs us : List R) (ys vs : List C) (w f : R → C → Int)
    (large : 6300000 ≤ m) (limit : 10000000*(2*p) ≤ 1822720*m)
    (cols : ∀ c ∈ ys ++ vs, axis m (total (xs ++ us) (fun r => w r c)))
    (rows : ∀ r ∈ xs ++ us, axis m (total (ys ++ vs) (w r)))
    (floor : ∀ r ∈ us, ∀ c ∈ vs, 4200000 ≤ w r c)
    (hf : ∀ r ∈ xs ++ us, ∀ c ∈ ys ++ vs, 0 ≤ f r c)
    (colCap : ∀ c ∈ ys, total (xs ++ us) (fun r => f r c) ≤ 10000000*(2*p))
    (rowCap : ∀ r ∈ xs, total (ys ++ vs) (f r) ≤ 10000000*(2*p))
    (globalCap : mass (xs ++ us) (ys ++ vs) f ≤ (2*p)*(5657300*m))
    (totalR : (xs.length : Int) + us.length = m) (totalC : (ys.length : Int) + vs.length = m) :
    (5657600*m)*((xs.length : Int)+ys.length-m) ≤
      mass xs ys (fun r c => w r c - f r c) := by
  obtain ⟨gap,square⟩ := constants (by omega) limit
  exact either_side xs us ys vs w f
    (fun c hc => padded_axis large (cols c hc)) (fun r hr => padded_axis large (rows r hr))
    floor hf colCap rowCap globalCap totalR totalC (by decide) gap square

#print axioms padding
#print axioms ghosts
#print axioms padded_axis
#print axioms padded_chain
#print axioms rate
#print axioms rate_835
#print axioms constants
#print axioms global
#print axioms local_charge
#print axioms strict_gap
#print axioms capacity

end Queens.SparseOrderNumbers
