import Std

namespace Queens.SparseMatrix

set_option maxRecDepth 10000
set_option maxHeartbeats 4000000

def triangle : List Nat := [
  24,
  20, 20,
  20, 23, 30,
  35, 36, 32, 25,
  48, 48, 42, 48, 24,
  48, 48, 48, 46, 27, 20,
  48, 48, 48, 31, 20, 20, 36,
  48, 48, 48, 28, 20, 20, 32, 46]

def entry (i j : Nat) : Nat :=
  let x := min i (14-i)
  let y := min j (14-j)
  let u := min x y
  let v := max x y
  triangle[v*(v+1)/2+u]?.getD 0

def row (i : Nat) := ((List.range 15).map (entry i)).sum
def column (j : Nat) := ((List.range 15).map fun i => entry i j).sum

theorem entries : ∀ i j : Fin 15, 20 ≤ entry i j ∧ entry i j ≤ 48 := by decide
theorem rows : ∀ i : Fin 15, row i = 534 := by decide
theorem columns : ∀ j : Fin 15, column j = 534 := by decide

/-- Transpose to cover both signs of the offset and reflect columns
    to cover both families. Use zero outside the board. -/
def cell (anti swap : Bool) (i j : Nat) : Nat :=
  if i < 15 ∧ j < 15 then
    let x := if swap then j else i
    let y := if swap then i else j
    entry x (if anti then 14-y else y)
  else 0

def diag (anti swap : Bool) (d : Nat) : Nat :=
  ((List.range 15).map fun i => cell anti swap i (i+d)).sum

theorem finite_diags :
    ∀ anti swap : Bool, ∀ d : Fin 15, diag anti swap d ≤ 404 := by decide

theorem diagonals (anti swap : Bool) (d : Nat) : diag anti swap d ≤ 404 := by
  by_cases h : d < 15
  · exact finite_diags anti swap ⟨d,h⟩
  have hz (i : Nat) : cell anti swap i (i+d) = 0 := by
    simp [cell, show ¬ i+d < 15 by omega]
  simp [diag, hz]
  decide

theorem interpolate (anti swap : Bool) (j k r : Nat) (hr : r ≤ k) :
    (k-r) * diag anti swap j + r * diag anti swap (j+1) ≤ 404*k := by
  have h₁ := Nat.mul_le_mul_left (k-r) (diagonals anti swap j)
  have h₂ := Nat.mul_le_mul_left r (diagonals anti swap (j+1))
  omega

def total (n : Nat) (f : Nat → Nat) := ((List.range n).map f).sum

theorem split_total (n m : Nat) (f : Nat → Nat) :
    total (n+m) f = total n f + total m (fun x => f (n+x)) := by
  simp [total, List.range_add, List.map_map, Function.comp_def]

theorem total_eq (n : Nat) (f g : Nat → Nat) (h : ∀ i, i < n → f i = g i) :
    total n f = total n g := by
  unfold total
  exact congrArg List.sum (List.map_congr_left fun i hi => h i (List.mem_range.mp hi))

theorem constant (n c : Nat) (f : Nat → Nat) (h : ∀ i, i < n → f i = c) :
    total n f = n*c := by
  rw [total_eq n f (fun _ => c) h]
  clear h
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [split_total, ih]
    simp [total, Nat.add_mul]

theorem collect (n a b : Nat) (f g : Nat → Nat) :
    total n (fun i => a*f i + b*g i) = a*total n f + b*total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    simp only [total, List.range_succ, List.map_append, List.sum_append,
               List.map_cons, List.map_nil, List.sum_cons, List.sum_nil,
               Nat.add_zero, Nat.mul_add] at ih ⊢
    omega

theorem blocks (n k : Nat) (f : Nat → Nat) :
    total (n*k) f = total n (fun i => total k fun s => f (i*k+s)) := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [Nat.succ_mul, split_total, ih]
    simp [total, List.range_succ]

theorem block_index (i k s : Nat) (hs : s < k) : (i*k+s)/k = i := by
  rw [Nat.add_comm, Nat.add_mul_div_right _ _ (by omega), Nat.div_eq_of_lt hs,
      Nat.zero_add]

/-- Coordinates after expanding each matrix entry to a constant k-by-k square. -/
def large (k i j : Nat) := entry (i/k) (j/k)

theorem expand_axis (k : Nat) (f : Nat → Nat) :
    total (15*k) (fun i => f (i/k)) = k * total 15 f := by
  rw [blocks]
  calc
    _ = total 15 (fun i => k*f i + 0*f i) := by
      apply total_eq
      intro i _
      simp only [Nat.zero_mul, Nat.add_zero]
      apply constant
      intro s hs
      rw [block_index i k s hs]
    _ = _ := by rw [collect]; simp

theorem large_rows (k i : Nat) (hi : i < 15*k) :
    total (15*k) (large k i) = 534*k := by
  have h : i/k < 15 := (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr hi
  change total (15*k) (fun j => entry (i/k) (j/k)) = _
  rw [expand_axis k (entry (i/k))]
  change k*row (i/k) = _
  rw [show row (i/k) = 534 from rows ⟨_,h⟩, Nat.mul_comm]

theorem large_columns (k j : Nat) (hj : j < 15*k) :
    total (15*k) (fun i => large k i j) = 534*k := by
  have h : j/k < 15 := (Nat.div_lt_iff_lt_mul (show 0 < k by omega)).mpr hj
  unfold large
  rw [expand_axis k (fun i => entry i (j/k))]
  change k*column (j/k) = _
  rw [show column (j/k) = 534 from columns ⟨_,h⟩, Nat.mul_comm]

theorem large_entries (k i j : Nat) (hi : i < 15*k) (hj : j < 15*k) :
    20 ≤ large k i j ∧ large k i j ≤ 48 := by
  have hk : 0 < k := by omega
  exact entries ⟨i/k, (Nat.div_lt_iff_lt_mul hk).mpr hi⟩
    ⟨j/k, (Nat.div_lt_iff_lt_mul hk).mpr hj⟩

theorem reflected_block (j k : Nat) (hj : j < 15*k) :
    (15*k-1-j)/k = 14-j/k := by
  have hk : 0 < k := by omega
  have hd : j/k ≤ 14 := Nat.le_of_lt_succ ((Nat.div_lt_iff_lt_mul hk).mpr hj)
  have hmod := Nat.mod_lt j hk
  have h := Nat.div_add_mod j k
  rw [Nat.mul_comm k (j/k)] at h
  have split : (14-j/k)*k + (j/k)*k = 14*k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel hd]
  rw [show 15*k-1-j = (14-j/k)*k + (k-1-j%k) by omega]
  exact block_index _ _ _ (by omega)

/-- An offset in a reflected, transposed or ordinary block matrix.
    Column indices beyond the square contribute zero by the definition of cell. -/
def largeDiag (anti swap : Bool) (k offset : Nat) :=
  total (15*k) fun i => cell anti swap (i/k) ((i+offset)/k)

theorem largeDiag_eq (anti swap : Bool) (j k r : Nat) (hr : r ≤ k) :
    largeDiag anti swap k (j*k+r) =
      (k-r)*diag anti swap j + r*diag anti swap (j+1) := by
  let f := fun i => cell anti swap i (i+j)
  let g := fun i => cell anti swap i (i+(j+1))
  unfold largeDiag
  rw [blocks]
  refine Eq.trans ?_ (collect 15 (k-r) r f g)
  apply total_eq
  intro i _
  have partition (h : Nat → Nat) :
      total k h = total (k-r) h + total r (fun x => h (k-r+x)) := by
    simpa only [Nat.sub_add_cancel hr] using split_total (k-r) r h
  rw [partition]
  congr 1
  · apply constant
    intro s hs
    have ht : s+r < k := by omega
    rw [block_index i k s (by omega),
        show i*k+s+(j*k+r) = (i+j)*k+(s+r) by rw [Nat.add_mul]; omega,
        block_index (i+j) k (s+r) ht]
  · apply constant
    intro s hs
    rw [block_index i k (k-r+s) (by omega),
        show i*k+(k-r+s)+(j*k+r) = (i+(j+1))*k+s by
          rw [Nat.add_mul, Nat.add_mul, Nat.one_mul]; omega,
        block_index (i+(j+1)) k s (by omega)]

theorem large_diagonals (anti swap : Bool) (k offset : Nat) (hk : 0 < k) :
    largeDiag anti swap k offset ≤ 404*k := by
  have hr := Nat.le_of_lt (Nat.mod_lt offset hk)
  have h := largeDiag_eq anti swap (offset/k) k (offset%k) hr
  rw [Nat.mul_comm (offset/k), Nat.div_add_mod] at h
  rw [h]
  exact interpolate _ _ _ _ _ hr

/-- Scan the physical board, allowing either sign and either slope. -/
def physicalDiag (anti swap : Bool) (k offset : Nat) :=
  total (15*k) fun i =>
    if i+offset < 15*k then
      let x := if swap then i+offset else i
      let y := if swap then i else i+offset
      large k x (if anti then 15*k-1-y else y)
    else 0

theorem physical_diagonals (anti swap : Bool) (k offset : Nat) (hk : 0 < k) :
    physicalDiag anti swap k offset ≤ 404*k := by
  refine Nat.le_trans ?_ (large_diagonals anti swap k offset hk)
  apply Nat.le_of_eq
  apply total_eq
  intro i hi
  have h := (Nat.div_lt_iff_lt_mul hk).mpr hi
  by_cases hj : i+offset < 15*k
  · have hj' := (Nat.div_lt_iff_lt_mul hk).mpr hj
    cases anti <;> cases swap <;>
      simp [large, cell, h, hj, hj', reflected_block i k hi, reflected_block _ k hj]
  · have hj' : ¬ (i+offset)/k < 15 := mt (Nat.div_lt_iff_lt_mul hk).mp hj
    simp [cell, hj, hj']

#print axioms physical_diagonals
#print axioms large_entries
#print axioms large_rows
#print axioms large_columns
#print axioms largeDiag_eq
#print axioms large_diagonals
#print axioms entries
#print axioms rows
#print axioms columns
#print axioms diagonals
#print axioms interpolate

end Queens.SparseMatrix
