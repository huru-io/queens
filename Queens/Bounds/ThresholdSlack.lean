import Queens.Bounds.Threshold25

namespace Queens.ThresholdSlack
open LineWeightNo Threshold25 GuardPrices Residual

inductive Move where
  | queen (p : Cell)
  | skipSum (s : Nat)
  | skipDiff (d : Int)
  deriving DecidableEq

def charge (w : Weights) : Move → Int
  | .queen p => cost w p
  | .skipSum s => w.sumDiag s
  | .skipDiff d => w.diffDiag d

def actions (xs : List Cell) (us : List Nat) (ud : List Int) :=
  xs.map Move.queen ++ us.map Move.skipSum ++ ud.map Move.skipDiff

def keep (w : Weights) : Move → Bool
  | .queen _ => true
  | .skipSum s => decide (w.sumDiag s ≠ 0)
  | .skipDiff d => decide (w.diffDiag d ≠ 0)

variable {xs : List Cell} {rs cs ss us : List Nat} {ds ud : List Int}
  {w : Weights} {b : Int} {ms : List Move}

theorem permuted {A : Type} (f : A → Int) {xs ys : List A} (h : xs.Perm ys) :
    total f xs = total f ys := by
  induction h with
  | nil => rfl
  | cons a _ ih => simpa [total] using congrArg (f a + ·) ih
  | swap => simp [total]; omega
  | trans _ _ h g => exact h.trans g

theorem split (w : Weights) (xs : List Cell) :
    total (cost w) xs = total w.row (xs.map Prod.fst) + total w.col (xs.map Prod.snd)
      + total w.sumDiag (xs.map up) + total w.diffDiag (xs.map down) := by
  induction xs with
  | nil => rfl
  | cons p xs ih =>
    simp only [total,List.map_cons,List.sum_cons,cost] at *
    omega

/-- The identity needs no sign assumptions. Row and column entries in Weights
    are the negatives of the dual prices used in the Python certificate. -/
theorem accounting (w : Weights)
    (row : (xs.map Prod.fst).Perm rs) (col : (xs.map Prod.snd).Perm cs)
    (su : (xs.map up ++ us).Perm ss) (di : (xs.map down ++ ud).Perm ds) :
    total (charge w) (actions xs us ud) = allowance rs cs ss ds w := by
  have eq := split w xs
  rw [permuted w.row row,permuted w.col col] at eq
  have hs := permuted w.sumDiag su
  have hd := permuted w.diffDiag di
  simp only [total,List.map_append,List.sum_append] at hs hd
  have ex : total (charge w) (actions xs us ud) =
      total (cost w) xs + total w.sumDiag us + total w.diffDiag ud := by
    simp only [total,actions,List.map_append,List.sum_append,List.map_map]
    rfl
  rw [ex,eq]
  unfold allowance total
  omega

theorem zero_skips (w : Weights) (ms : List Move) :
    total (charge w) (ms.filter (keep w)) = total (charge w) ms := by
  induction ms with
  | nil => rfl
  | cons a ms ih =>
    simp only [List.filter_cons]
    split
    · simpa [total] using congrArg (charge w a + ·) ih
    · rename_i h
      have z : charge w a = 0 := by cases a <;> simp_all [keep,charge]
      rw [ih]
      simp [total,z]

def Budget (w : Weights) (b : Int) (ms : List Move) :=
  total (charge w) ms = b ∧ ∀ a ∈ ms, 0 ≤ charge w a

theorem balance (u : UsesLines xs rs cs ss ds)
    (cells : ∀ x ∈ xs, 0 ≤ cost w x)
    (plus : ∀ s, 0 ≤ w.sumDiag s) (minus : ∀ d, 0 ≤ w.diffDiag d) :
    ∃ us ud, (xs.map up ++ us).Perm ss ∧ (xs.map down ++ ud).Perm ds ∧
      Budget w (allowance rs cs ss ds w) (actions xs us ud) := by
  obtain ⟨ss',hs⟩ := u.sumsUsed
  obtain ⟨ds',hd⟩ := u.diffsUsed
  refine ⟨ss',ds',hs,hd,accounting w u.rowsUsed u.colsUsed hs hd,?_⟩
  intro a ha
  simp only [actions,List.mem_append,List.mem_map] at ha
  rcases ha with ((⟨p,hp,rfl⟩ | ⟨s,_,rfl⟩) | ⟨d,_,rfl⟩)
  · exact cells p hp
  · exact plus s
  · exact minus d

theorem Budget.drop_zero (ok : Budget w b ms) : Budget w b (ms.filter (keep w)) :=
  ⟨(zero_skips w ms).trans ok.1,fun a h => ok.2 a (List.mem_filter.mp h).1⟩

theorem Budget.reorder (ok : Budget w b ms) {other : List Move} (perm : ms.Perm other) :
    Budget w b other :=
  ⟨(permuted _ perm).symm.trans ok.1,fun a h => ok.2 a (perm.mem_iff.mpr h)⟩

theorem nonneg {xs : List Move} (h : ∀ a ∈ xs, 0 ≤ charge w a) :
    0 ≤ total (charge w) xs := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    rw [List.forall_mem_cons] at h
    exact Int.add_nonneg h.1 (ih h.2)

theorem Budget.tail (ok : Budget w b ms) {a : Move} {rest : List Move}
    (perm : ms.Perm (a :: rest)) :
    0 ≤ charge w a ∧ charge w a ≤ b ∧ Budget w (b - charge w a) rest := by
  obtain ⟨e,h⟩ := ok.reorder perm
  rw [List.forall_mem_cons] at h
  change charge w a + total (charge w) rest = b at e
  have t := nonneg h.2
  exact ⟨h.1,by omega,by omega,h.2⟩

theorem Budget.after (ok : Budget w b ms) {taken rest : List Move}
    (perm : ms.Perm (taken ++ rest)) :
    total (charge w) taken ≤ b ∧ Budget w (b - total (charge w) taken) rest := by
  obtain ⟨e,h⟩ := ok.reorder perm
  have h' : ∀ a ∈ rest, 0 ≤ charge w a := fun a m => h a (List.mem_append.mpr (.inr m))
  have t := nonneg h'
  simp only [total,List.map_append,List.sum_append] at e t
  exact ⟨by unfold total; omega, by unfold total; omega,h'⟩

theorem Budget.afford (ok : Budget w b ms) {a : Move} (mem : a ∈ ms) : charge w a ≤ b := by
  obtain ⟨pre,post,h⟩ := List.append_of_mem mem
  subst ms
  have left := ok.after (taken := pre) (rest := a :: post) (List.Perm.refl _)
  have next := left.2.tail (List.Perm.refl _)
  have hp := nonneg (w := w) (xs := pre)
    (fun x hx => ok.2 x (List.mem_append.mpr (.inl hx)))
  omega

theorem Budget.force_sum (ok : Budget w b (actions xs us ud))
    (su : (xs.map up ++ us).Perm ss) {s : Nat} (mem : s ∈ ss)
    (high : b < w.sumDiag s) : s ∈ xs.map up := by
  rcases List.mem_append.mp (su.mem_iff.mpr mem) with used | unused
  · exact used
  · exact False.elim (Int.not_le_of_gt high
      (ok.afford (a := .skipSum s) (by simp [actions,unused])))

theorem Budget.force_diff (ok : Budget w b (actions xs us ud))
    (di : (xs.map down ++ ud).Perm ds) {d : Int} (mem : d ∈ ds)
    (high : b < w.diffDiag d) : d ∈ xs.map down := by
  rcases List.mem_append.mp (di.mem_iff.mpr mem) with used | unused
  · exact used
  · exact False.elim (Int.not_le_of_gt high
      (ok.afford (a := .skipDiff d) (by simp [actions,unused])))

/-- This matches the recursive guard on a search path. -/
def Pass (w : Weights) : Int → List Move → Prop
  | left, [] => left = 0
  | left, a :: more => 0 ≤ charge w a ∧ charge w a ≤ left ∧ Pass w (left - charge w a) more

theorem Budget.pass (ok : Budget w b ms) {ordered : List Move} (perm : ms.Perm ordered) :
    Pass w b ordered := by
  have q := ok.reorder perm
  clear perm ok
  induction ordered generalizing b with
  | nil => exact q.1.symm
  | cons a more ih =>
    have e := q.tail (List.Perm.refl _)
    exact ⟨e.1,e.2.1,ih e.2.2⟩

theorem ordinary {n : Nat} {pins : Clues} {f : Board} (sol : Completes n pins f)
    (cells : ∀ p, Allowed n pins p → 0 ≤ cost w p)
    (plus : ∀ s, 0 ≤ w.sumDiag s) (minus : ∀ d, 0 ≤ w.diffDiag d) :
    ∃ us ud, ((placement n pins f).map up ++ us).Perm (sums n pins) ∧
      ((placement n pins f).map down ++ ud).Perm (diffs n pins) ∧
      Budget w (costTotal n pins w) (actions (placement n pins f) us ud) := by
  have kept : ∀ p ∈ placement n pins f, Allowed n pins p := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨r,hr,f r,(restrict_completion sol).2.1 ⟨r,hr⟩,rfl⟩
  exact balance (uses_lines sol _ kept _ _ labels) (fun p h => cells p (kept p h)) plus minus

theorem ordinary_pass {n : Nat} {pins : Clues} {f : Board} (sol : Completes n pins f)
    (cells : ∀ p, Allowed n pins p → 0 ≤ cost w p)
    (plus : ∀ s, 0 ≤ w.sumDiag s) (minus : ∀ d, 0 ≤ w.diffDiag d) :
    ∃ us ud, ((placement n pins f).map up ++ us).Perm (sums n pins) ∧
      ((placement n pins f).map down ++ ud).Perm (diffs n pins) ∧
      ∀ ordered, ((actions (placement n pins f) us ud).filter (keep w)).Perm ordered →
        Pass w (costTotal n pins w) ordered := by
  obtain ⟨us,ud,hs,hd,h⟩ := ordinary sol cells plus minus
  exact ⟨us,ud,hs,hd,fun _ hp => h.drop_zero.pass hp⟩

/-- The six-pin certificate at 28 has two units of slack. -/
def pins28 : Clues := [(11,12),(12,14),(13,16),(14,11),(15,13),(16,15)]

def axis28 (j : Nat) := mag (min (j : Int) (27-j) - 5)
def diag28 (v : Int) := max 0 (9 - mag v)

def w28 : Weights := ⟨fun r => axis28 r - 5, fun c => axis28 c - 4,
  fun s => diag28 (s-27), diag28⟩

theorem scaled_axis (x : Nat) : axis 27 10 9 x = 2 * axis28 x - 9 := by
  unfold axis axis28 mag
  omega

theorem scaled_diag (v : Int) : diag 10 9 v = 2 * diag28 v := by
  unfold diag diag28 mag
  omega

theorem cells28 (p : Cell) : 0 ≤ cost w28 p := by
  have h := folded_cost 27 10 9 p
  simp only [cost,folded,scaled_axis,scaled_diag] at h
  simp only [cost,w28]
  omega

theorem budget28 : costTotal 28 pins28 w28 = 2 := by decide +kernel

theorem pass28 {f : Board} (sol : Completes 28 pins28 f) :
    ∃ us ud, ((placement 28 pins28 f).map up ++ us).Perm (sums 28 pins28) ∧
      ((placement 28 pins28 f).map down ++ ud).Perm (diffs 28 pins28) ∧
      ∀ ordered, ((actions (placement 28 pins28 f) us ud).filter (keep w28)).Perm ordered →
        Pass w28 2 ordered := by
  have h (v : Int) : 0 ≤ diag28 v := by unfold diag28; omega
  have claim := ordinary_pass sol (fun p _ => cells28 p) (fun s => h (s-27)) h
  rw [budget28] at claim
  exact claim

#print axioms accounting
#print axioms balance
#print axioms Budget.after
#print axioms Budget.afford
#print axioms Budget.force_sum
#print axioms Budget.force_diff
#print axioms Budget.pass
#print axioms ordinary
#print axioms ordinary_pass
#print axioms budget28
#print axioms pass28

end Queens.ThresholdSlack
