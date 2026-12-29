import Queens.Bounds.ThresholdAssembly

namespace Queens.ThresholdFractional
open ThresholdProduct ThresholdAssembly

abbrev Square := Int × Int
abbrev Label := Square → Int

def sumLine : Label := fun p => p.1 + p.2
def diffLine : Label := fun p => p.1 - p.2

def copies {A : Type} (d : Nat) (xs : List A) := (List.replicate d xs).flatten

def load (xs : Clues) (line : Label) (i : Int) := (xs.map line).count i

/-- A level-d assignment has one numerator unit per list entry.
    Rows and columns outside the board have load zero. -/
structure Full (n d : Nat) (xs : Clues) : Prop where
  row : ∀ i, load xs Prod.fst i = if i ∈ indices n then d else 0
  col : ∀ i, load xs Prod.snd i = if i ∈ indices n then d else 0
  up : ∀ i, load xs sumLine i ≤ d
  down : ∀ i, load xs diffLine i ≤ d

/-- For valid pins in distinct rows, the residual line loads are equivalent to full
loads after adding `d` copies of each pin.
Each occupied line has residual capacity zero. -/
structure Free (n d : Nat) (qs xs : Clues) : Prop where
  row : ∀ i, load xs Prod.fst i = if i ∈ indices n ∧ i ∉ qs.map Prod.fst then d else 0
  col : ∀ i, load xs Prod.snd i = if i ∈ indices n ∧ i ∉ qs.map Prod.snd then d else 0
  up : ∀ i, load xs sumLine i ≤ if i ∈ qs.map sumLine then 0 else d
  down : ∀ i, load xs diffLine i ≤ if i ∈ qs.map diffLine then 0 else d

def Fractional (n : Nat) (qs : Clues) :=
  ∃ d : Nat, 0 < d ∧ ∃ xs, Free n d qs xs

def WithPins (n : Nat) (qs : Clues) :=
  ∃ d : Nat, 0 < d ∧ ∃ xs, Full n d (copies d qs ++ xs)

theorem map_copies {A B : Type} (f : A → B) (d : Nat) (xs : List A) :
    (copies d xs).map f = copies d (xs.map f) := by
  induction d with
  | zero => rfl
  | succ d ih =>
    unfold copies at *
    rw [List.replicate_succ,List.flatten_cons,List.map_append,ih,
        List.replicate_succ,List.flatten_cons]

theorem count_copies (d : Nat) (xs : List Int) (i : Int) :
    (copies d xs).count i = d * xs.count i := by
  induction d with
  | zero => simp [copies]
  | succ d ih =>
    unfold copies at *
    rw [List.replicate_succ,List.flatten_cons,List.count_append,ih,
        Nat.succ_mul,Nat.add_comm]

theorem sum_copies {A : Type} (f : A → Int) (d : Nat) (xs : List A) :
    ((copies d xs).map f).sum = (d:Int) * (xs.map f).sum := by
  induction d with
  | zero => simp [copies]
  | succ d ih =>
    unfold copies at *
    rw [List.replicate_succ,List.flatten_cons,List.map_append,List.sum_append,ih,
        Int.natCast_succ,Int.add_mul,Int.one_mul,Int.add_comm]

variable {n d : Nat} {qs xs : Clues}

theorem add_pins (line : Label) (unique : (qs.map line).Nodup) (i : Int) :
    load (copies d qs ++ xs) line i =
      (if i ∈ qs.map line then d else 0) + load xs line i := by
  unfold load
  rw [List.map_append,map_copies,List.count_append,count_copies,unique.count]
  split <;> simp

theorem axis_iff (line : Label) (unique : (qs.map line).Nodup)
    (fits : qs.map line ⊆ indices n) (i : Int) :
    (load (copies d qs ++ xs) line i = if i ∈ indices n then d else 0) ↔
    (load xs line i = if i ∈ indices n ∧ i ∉ qs.map line then d else 0) := by
  rw [add_pins line unique]
  by_cases h : i ∈ qs.map line
  · simp [h,fits h]
  · simp [h]

theorem diag_iff (line : Label) (unique : (qs.map line).Nodup) (i : Int) :
    load (copies d qs ++ xs) line i ≤ d ↔
    load xs line i ≤ if i ∈ qs.map line then 0 else d := by
  rw [add_pins line unique]
  split <;> omega

theorem free_iff (ok : Residual.Valid n qs) (nd : (qs.map Prod.fst).Nodup) :
    Free n d qs xs ↔ Full n d (copies d qs ++ xs) := by
  have axes (line : Label) (pick : ∀ p ∈ qs, line p ∈ indices n) : qs.map line ⊆ indices n := by
    intro i mem
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact pick _ hp
  have unique (line : Label) (pick : ∀ p q : Square, Safe p.1 p.2 q.1 q.2 → line p ≠ line q) :
      (qs.map line).Nodup := by
    apply List.pairwise_map.mpr
    apply (List.pairwise_map.mp nd).imp_of_mem
    intro p q hp hq ne
    exact pick p q (ok.2 p hp q hq ne)
  have col := unique Prod.snd (fun _ _ h => h.1)
  have up := unique sumLine (fun _ _ h => h.2.1)
  have down := unique diffLine (fun _ _ h => h.2.2)
  have rowIn := axes Prod.fst (fun p h => (ok.1 p h).1)
  have colIn := axes Prod.snd (fun p h => (ok.1 p h).2.1)
  constructor
  · intro a
    exact ⟨fun i => (axis_iff _ nd rowIn i).mpr (a.row i),
      fun i => (axis_iff _ col colIn i).mpr (a.col i),
      fun i => (diag_iff _ up i).mpr (a.up i),
      fun i => (diag_iff _ down i).mpr (a.down i)⟩
  · intro a
    exact ⟨fun i => (axis_iff _ nd rowIn i).mp (a.row i),
      fun i => (axis_iff _ col colIn i).mp (a.col i),
      fun i => (diag_iff _ up i).mp (a.up i),
      fun i => (diag_iff _ down i).mp (a.down i)⟩

theorem models_agree (ok : Residual.Valid n qs) (nd : (qs.map Prod.fst).Nodup) :
    Fractional n qs ↔ WithPins n qs := by
  unfold Fractional WithPins
  simp only [free_iff ok nd]

end Queens.ThresholdFractional
