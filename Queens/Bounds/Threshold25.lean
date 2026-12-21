import Queens.Bounds.GuardPrices

namespace Queens.Threshold25
open LineWeightNo Residual GuardPrices

def sums (n : Nat) (pins : Clues) : List Nat :=
  (List.range (2*n)).filter fun s => pins.all fun p => decide ((s : Int) ≠ p.1 + p.2)

def diffs (n : Nat) (pins : Clues) : List Int :=
  ((List.range (2*n)).map fun (j : Nat) => (j : Int) - n).filter fun d =>
    pins.all fun p => decide (d ≠ p.1 - p.2)

def costTotal (n : Nat) (pins : Clues) (w : Weights) : Int :=
  total w.row ((rows n pins).map Int.toNat) +
  total w.col ((freeCols n pins).map Int.toNat) +
  total w.sumDiag (sums n pins) + total w.diffDiag (diffs n pins)

def Allowed (n : Nat) (pins : Clues) (p : Cell) :=
  ∃ r ∈ rows n pins, ∃ c ∈ candidates n pins r, p = square r c

theorem labels {n : Nat} {pins : Clues} (p : Cell) (allowed : Allowed n pins p) :
    up p ∈ sums n pins ∧ down p ∈ diffs n pins := by
  obtain ⟨r,hr,c,hc,rfl⟩ := allowed
  obtain ⟨lr,ur⟩ := mem_indices.mp (mem_rows.mp hr).1
  obtain ⟨bounds,avoids⟩ := mem_candidates.mp hc
  obtain ⟨lc,uc⟩ := mem_indices.mp bounds
  simp only [sums,diffs,List.mem_filter,List.all_eq_true,decide_eq_true_eq,
    List.mem_range,List.mem_map,square,up,down]
  constructor
  · refine ⟨by omega,?_⟩
    intro q hq
    have := (avoids q hq).2.1
    omega
  · refine ⟨⟨(r-c+n).toNat,by omega,by omega⟩,?_⟩
    intro q hq
    have := (avoids q hq).2.2
    omega

theorem reject {n : Nat} {pins : Clues} (w : Weights)
    (cell : ∀ p, Allowed n pins p → 0 ≤ cost w p)
    (plus : ∀ s, 0 ≤ w.sumDiag s) (minus : ∀ d, 0 ≤ w.diffDiag d)
    (negative : costTotal n pins w < 0) :
    ¬ ∃ f, Completes n pins f := by
  rintro ⟨f,ok⟩
  have kept : ∀ p ∈ placement n pins f, Allowed n pins p := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨r,hr,f r,(restrict_completion ok).2.1 ⟨r,hr⟩,rfl⟩
  exact excludes_placement (Allowed n pins) _ _ _ _ w cell plus minus negative
    ⟨_,kept,uses_lines ok _ kept _ _ labels⟩

def mag (z : Int) := max z (-z)
def axis (M v h : Int) (j : Nat) : Int :=
  mag (2 * min (j : Int) (M-j) - v) - h
def diag (v h z : Int) : Int := 2 * max 0 (h - max (v % 2) (mag z))
def folded (M v h : Int) : Weights :=
  ⟨axis M v h,axis M v h,fun s => diag v h (s-M),diag v h⟩

theorem diag_nonnegative (v h z : Int) : 0 ≤ diag v h z := by
  unfold diag
  omega

theorem parity (v x : Int) : v % 2 ≤ mag (2*x-v) := by
  unfold mag
  omega

theorem triangle (v h x y : Int) :
    0 ≤ (mag (2*x-v)-h) + (mag (2*y-v)-h) + diag v h (x-y) := by
  have a := parity v x
  have b := parity v y
  unfold diag mag at *
  omega

theorem folded_cost (M v h : Int) (p : Cell) : 0 ≤ cost (folded M v h) p := by
  obtain ⟨r,c⟩ := p
  have tri := triangle v h (min r (M-(r : Int))) (min c (M-(c : Int)))
  simp only [cost,folded,up,down,axis,Int.natCast_add]
  unfold diag mag at *
  omega

theorem folded_reject {n : Nat} {pins : Clues} {M v h : Int}
    (negative : costTotal n pins (folded M v h) < 0) : ¬ ∃ f, Completes n pins f :=
  reject _ (fun p _ => folded_cost M v h p) (fun _ => diag_nonnegative v h _)
    (diag_nonnegative v h) negative

def pins25 : Clues := [(9,10),(10,12),(11,14),(12,9),(13,11),(14,13)]
def pins26 : Clues := [(10,11),(11,13),(12,15),(13,10),(14,12),(15,14)]
abbrev pins27 := pins26

theorem valid25 : Valid 25 pins25 ∧ (pins25.map Prod.fst).Nodup ∧ pins25.length = 6 :=
  by decide +kernel
theorem valid26 : Valid 26 pins26 ∧ (pins26.map Prod.fst).Nodup ∧ pins26.length = 6 :=
  by decide +kernel
theorem valid27 : Valid 27 pins27 ∧ (pins27.map Prod.fst).Nodup ∧ pins27.length = 6 :=
  by decide +kernel

theorem total25 : costTotal 25 pins25 (folded 23 8 8) = -8 := by decide +kernel
theorem total26 : costTotal 26 pins26 (folded 25 10 8) = -4 := by decide +kernel
theorem total27 : costTotal 27 pins27 (folded 25 9 8) = -2 := by decide +kernel

theorem no25 : ¬ ∃ f, Completes 25 pins25 f := by
  apply folded_reject (M:=23) (v:=8) (h:=8)
  rw [total25]
  decide

theorem no26 : ¬ ∃ f, Completes 26 pins26 f := by
  apply folded_reject (M:=25) (v:=10) (h:=8)
  rw [total26]
  decide

theorem no27 : ¬ ∃ f, Completes 27 pins27 f := by
  apply folded_reject (M:=25) (v:=9) (h:=8)
  rw [total27]
  decide

def Guaranteed (n k : Nat) : Prop :=
  ∀ pins : Clues, Valid n pins → (pins.map Prod.fst).Nodup → pins.length ≤ k →
    ∃ f, Completes n pins f

theorem upper_bound {n k : Nat} (side : n = 25 ∨ n = 26 ∨ n = 27)
    (guarantee : Guaranteed n k) : k ≤ 5 := by
  apply Nat.le_of_not_gt
  intro larger
  rcases side with rfl | rfl | rfl
  · exact no25 (guarantee pins25 valid25.1 valid25.2.1 (by rw [valid25.2.2]; omega))
  · exact no26 (guarantee pins26 valid26.1 valid26.2.1 (by rw [valid26.2.2]; omega))
  · exact no27 (guarantee pins27 valid27.1 valid27.2.1 (by rw [valid27.2.2]; omega))

#print axioms reject
#print axioms parity
#print axioms triangle
#print axioms folded_cost
#print axioms folded_reject
#print axioms valid25
#print axioms valid26
#print axioms valid27
#print axioms total25
#print axioms total26
#print axioms total27
#print axioms no25
#print axioms no26
#print axioms no27
#print axioms upper_bound

end Queens.Threshold25
