import Std

namespace Queens.LineWeightNo

abbrev Cell := Nat × Nat

def up (p : Cell) : Nat := p.1 + p.2
def down (p : Cell) : Int := (p.1 : Int) - (p.2 : Int)

def total {α : Type} (w : α → Int) (xs : List α) : Int := (xs.map w).sum

private theorem total_perm {α : Type} (w : α → Int) {xs ys : List α}
    (h : xs.Perm ys) : total w xs = total w ys := by
  induction h with
  | nil => rfl
  | cons a h ih => simpa [total] using congrArg (w a + ·) ih
  | swap a b xs => simp [total]; omega
  | trans h₁ h₂ ih₁ ih₂ => exact ih₁.trans ih₂

private theorem total_nonneg {α : Type} (w : α → Int) (xs : List α)
    (h : ∀ a ∈ xs, 0 ≤ w a) : 0 ≤ total w xs := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    have ha := h a (by simp)
    have ht := ih (fun b hb => h b (by simp [hb]))
    change 0 ≤ w a + total w xs
    omega

structure Weights where
  row : Nat → Int
  col : Nat → Int
  sumDiag : Nat → Int
  diffDiag : Int → Int

def cost (w : Weights) (p : Cell) : Int :=
  w.row p.1 + w.col p.2 + w.sumDiag (up p) + w.diffDiag (down p)

private theorem split_cost (w : Weights) (xs : List Cell) :
    total (cost w) xs = total w.row (xs.map Prod.fst) + total w.col (xs.map Prod.snd)
      + total w.sumDiag (xs.map up) + total w.diffDiag (xs.map down) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [total, List.map_cons, List.sum_cons, cost] at *
    omega

/-- Each listed row/column is used exactly as often as listed. A diagonal list is
    the used diagonals plus the unused capacities, in arbitrary order. -/
structure UsesLines (xs : List Cell) (rows cols sums : List Nat) (diffs : List Int) : Prop where
  rowsUsed : (xs.map Prod.fst).Perm rows
  colsUsed : (xs.map Prod.snd).Perm cols
  sumsUsed : ∃ unused, (xs.map up ++ unused).Perm sums
  diffsUsed : ∃ unused, (xs.map down ++ unused).Perm diffs

private theorem budget {α : Type} (w : α → Int) (h : ∀ a, 0 ≤ w a)
    {used allLines : List α} (cover : ∃ unused, (used ++ unused).Perm allLines) :
    total w used ≤ total w allLines := by
  obtain ⟨unused, hp⟩ := cover
  have he := total_perm w hp
  have hn := total_nonneg w unused (fun a _ => h a)
  simp only [total, List.map_append, List.sum_append] at *
  omega

/-- A feasible placement cannot coexist with a line-weight certificate. -/
theorem excludes_placement (allowed : Cell → Prop) (rows cols sums : List Nat)
    (diffs : List Int) (w : Weights)
    (hcell : ∀ p, allowed p → 0 ≤ cost w p)
    (hs : ∀ s, 0 ≤ w.sumDiag s) (hd : ∀ d, 0 ≤ w.diffDiag d)
    (hneg : total w.row rows + total w.col cols +
      total w.sumDiag sums + total w.diffDiag diffs < 0) :
    ¬ ∃ xs : List Cell, (∀ p ∈ xs, allowed p) ∧ UsesLines xs rows cols sums diffs := by
  rintro ⟨xs, ha, hu⟩
  have hcost := total_nonneg (cost w) xs (fun p hp => hcell p (ha p hp))
  have hsplit := split_cost w xs
  have hr := total_perm w.row hu.rowsUsed
  have hc := total_perm w.col hu.colsUsed
  have hsum := budget w.sumDiag hs hu.sumsUsed
  have hdiff := budget w.diffDiag hd hu.diffsUsed
  omega

private theorem member_le {w : Cell → Int} {p : Cell} {xs : List Cell}
    (nonneg : ∀ e ∈ xs, 0 ≤ w e) (mem : p ∈ xs) : w p ≤ total w xs := by
  induction xs with
  | nil => simp at mem
  | cons e rest ih =>
    have tail : ∀ f ∈ rest, 0 ≤ w f := fun f hf => nonneg f (List.mem_cons_of_mem _ hf)
    have first := nonneg e (List.mem_cons_self ..)
    change w p ≤ w e + total w rest
    rcases List.mem_cons.mp mem with hp | hp
    · have h := total_nonneg w rest tail
      subst p
      omega
    · have h := ih tail hp
      omega

def allowance (rows cols sums : List Nat) (diffs : List Int) (w : Weights) : Int :=
  total w.row rows + total w.col cols + total w.sumDiag sums + total w.diffDiag diffs

/-- A single price assignment can exclude many cells at once. -/
theorem selected_cost {xs : List Cell} {rows cols sums : List Nat} {diffs : List Int}
    (hu : UsesLines xs rows cols sums diffs) (w : Weights)
    (ha : ∀ e ∈ xs, 0 ≤ cost w e)
    (hs : ∀ s, 0 ≤ w.sumDiag s) (hd : ∀ d, 0 ≤ w.diffDiag d)
    {p : Cell} (hp : p ∈ xs) : cost w p ≤ allowance rows cols sums diffs w := by
  have h := member_le ha hp
  have hspl := split_cost w xs
  have hr := total_perm w.row hu.rowsUsed
  have hc := total_perm w.col hu.colsUsed
  have hsum := budget w.sumDiag hs hu.sumsUsed
  have hdiff := budget w.diffDiag hd hu.diffsUsed
  unfold allowance
  omega

/-- Each step needs nonnegative cell costs only on the surviving domain. -/
inductive Trim (rows cols sums : List Nat) (diffs : List Int) (start : Cell → Prop) :
    (Cell → Prop) → Prop where
  | base : Trim rows cols sums diffs start start
  | step {live : Cell → Prop} (prev : Trim rows cols sums diffs start live)
      (w : Weights) (ok : ∀ p, live p → 0 ≤ cost w p)
      (hs : ∀ s, 0 ≤ w.sumDiag s) (hd : ∀ d, 0 ≤ w.diffDiag d) :
      Trim rows cols sums diffs start
        (fun p => live p ∧ cost w p ≤ allowance rows cols sums diffs w)

theorem trim_sound {xs : List Cell} {rows cols sums : List Nat} {diffs : List Int}
    {start live : Cell → Prop} (steps : Trim rows cols sums diffs start live)
    (hu : UsesLines xs rows cols sums diffs) (ha : ∀ e ∈ xs, start e) :
    ∀ e ∈ xs, live e := by
  induction steps with
  | base => exact ha
  | step _ w ok hs hd ih =>
    exact fun e he => ⟨ih e he, selected_cost hu w (fun p hp => ok p (ih p hp)) hs hd he⟩

/-- A cell assigned to either diagonal gets a rebate covering any shortfall. -/
theorem oriented (p : Cell) (w : Weights) (t m : Int)
    (lower : m ≤ w.row p.1 + t + w.col p.2)
    (chosen : t - m ≤ w.sumDiag (up p) ∨ t - m ≤ w.diffDiag (down p))
    (hs : 0 ≤ w.sumDiag (up p)) (hd : 0 ≤ w.diffDiag (down p)) :
    0 ≤ cost w p := by
  unfold cost
  omega

end Queens.LineWeightNo

#print axioms Queens.LineWeightNo.oriented
#print axioms Queens.LineWeightNo.selected_cost
#print axioms Queens.LineWeightNo.trim_sound

#print axioms Queens.LineWeightNo.excludes_placement
