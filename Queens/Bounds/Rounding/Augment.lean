import Queens.Bounds.Rounding.Frame

/-!
# Four-cell augmentations (section 5 of `sparse-rounding-audit.md`)

A rainbow partial placement `P` misses a free row `x` and a free column `y`.
Let `C` be a set of *clean* cells. The clean cells avoid all diagonals of the
current rainbow set. If `P` misses at most `η m` rows and the clean cells and
constants satisfy the row, column, rectangle and numerical bounds of
`exists_walk`, one can trade three cells `a, b, d` of `P` for the four clean cells

    (x, a.2), (a.1, b.2), (b.1, d.2), (d.1, y),

which raises the placement by one. The proof counts walks and subtracts the
at most `15 |P|²` degenerate ones; it is existence only.
-/

namespace Queens.Rounding

open Finset

namespace Frame

variable {m : ℕ} {F : Frame m}

/-- Unmatched columns. -/
theorem card_free_cols {P : Finset (Cell m)} (hP : F.Rainbow P) :
    (univ \ P.image Prod.snd).card = m - P.card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injOn]
  intro e he f hf h
  exact hP.eq_of_col he hf h

/-- Unmatched rows. -/
theorem card_free_rows {P : Finset (Cell m)} (hP : F.Rainbow P) :
    (univ \ P.image Prod.fst).card = m - P.card := by
  rw [card_sdiff_of_subset (subset_univ _), card_univ, Fintype.card_fin,
    card_image_of_injOn]
  intro e he f hf h
  exact hP.eq_of_row he hf h

/-- Any set of columns is matched by `P`, apart from the unmatched ones. -/
theorem cols_matched {P : Finset (Cell m)} (hP : F.Rainbow P) (Y : Finset (Fin m)) :
    Y.card ≤ (P.filter (fun a => a.2 ∈ Y)).card + (m - P.card) := by
  have hsub : Y ⊆ (P.filter (fun a => a.2 ∈ Y)).image Prod.snd ∪
      (univ \ P.image Prod.snd) := by
    intro j hj
    by_cases h : j ∈ P.image Prod.snd
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
      exact mem_union_left _ (mem_image.2 ⟨a, mem_filter.2 ⟨ha, hj⟩, rfl⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, h⟩)
  calc Y.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      rw [card_free_cols hP]
      exact Nat.add_le_add_right card_image_le _

/-- Any set of rows is matched by `P`, apart from the unmatched ones. -/
theorem rows_matched {P : Finset (Cell m)} (hP : F.Rainbow P) (X : Finset (Fin m)) :
    X.card ≤ (P.filter (fun a => a.1 ∈ X)).card + (m - P.card) := by
  have hsub : X ⊆ (P.filter (fun a => a.1 ∈ X)).image Prod.fst ∪
      (univ \ P.image Prod.fst) := by
    intro j hj
    by_cases h : j ∈ P.image Prod.fst
    · obtain ⟨a, ha, rfl⟩ := mem_image.1 h
      exact mem_union_left _ (mem_image.2 ⟨a, mem_filter.2 ⟨ha, hj⟩, rfl⟩)
    · exact mem_union_right _ (mem_sdiff.2 ⟨mem_univ _, h⟩)
  calc X.card ≤ _ := card_le_card hsub
    _ ≤ _ := card_union_le _ _
    _ ≤ _ := by
      rw [card_free_rows hP]
      exact Nat.add_le_add_right card_image_le _

/-- Counting cells of `s` with rows in `S` by rows and by columns. -/
theorem card_rows_eq_sum (s : Finset (Cell m)) (S : Finset (Fin m)) :
    (s.filter (fun e => e.1 ∈ S)).card =
      ∑ i ∈ S, (s.filter (fun e => e.1 = i)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.fst) (t := S)]
  · apply sum_congr rfl
    intro i hi
    congr 1
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hi⟩, h2⟩
  · intro e he
    exact (mem_filter.1 he).2

theorem card_cols_eq_sum (s : Finset (Cell m)) (U : Finset (Fin m)) :
    (s.filter (fun e => e.2 ∈ U)).card =
      ∑ j ∈ U, (s.filter (fun e => e.2 = j)).card := by
  rw [card_eq_sum_card_fiberwise (f := Prod.snd) (t := U)]
  · apply sum_congr rfl
    intro i hi
    congr 1
    ext e
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨h1, _⟩, h2⟩; exact ⟨h1, h2⟩
    · rintro ⟨h1, h2⟩; exact ⟨⟨h1, h2 ▸ hi⟩, h2⟩
  · intro e he
    exact (mem_filter.1 he).2

/-- **Dense rows see many dense columns.** Assume `β ≥ 0`, every row has at least
`δ m` cells of `C`, and each rectangle contains at most `ρ |X||Y| + z m²` cells of
`C`. Call a column high if it has at least `β m` cells of `C` in rows `S`. Then
`|S| δ m ≤ ρ |S| |high| + (z + β) m²`. -/
theorem high_cols (C : Finset (Cell m)) (S : Finset (Fin m)) {δ ρ z β : ℝ}
    (hβ : 0 ≤ β)
    (hdeg : ∀ i, δ * m ≤ ((C.filter (fun e => e.1 = i)).card : ℝ))
    (hrect : ∀ X Y : Finset (Fin m),
      ((C.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤
        ρ * X.card * Y.card + z * (m : ℝ) ^ 2) :
    (S.card : ℝ) * (δ * m) ≤
      ρ * S.card *
        (univ.filter (fun j => β * m ≤
          ((C.filter (fun e => e.1 ∈ S ∧ e.2 = j)).card : ℝ))).card +
      (z + β) * (m : ℝ) ^ 2 := by
  set s := C.filter (fun e => e.1 ∈ S) with hs
  set U := univ.filter (fun j => β * m ≤
          ((C.filter (fun e => e.1 ∈ S ∧ e.2 = j)).card : ℝ)) with hU
  have fib (j : Fin m) : s.filter (fun e => e.2 = j) =
      C.filter (fun e => e.1 ∈ S ∧ e.2 = j) := by
    rw [hs, filter_filter]
  -- lower count by rows
  have low : (S.card : ℝ) * (δ * m) ≤ s.card := by
    rw [hs, card_rows_eq_sum, Nat.cast_sum]
    calc (S.card : ℝ) * (δ * m) = ∑ _i ∈ S, δ * m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun i _ => hdeg i)
  -- upper count by columns
  have total : (s.card : ℝ) = ∑ j, ((s.filter (fun e => e.2 = j)).card : ℝ) := by
    have h := card_cols_eq_sum s univ
    simp only [mem_univ, filter_true] at h
    rw [h, Nat.cast_sum]
  have split : ∑ j ∈ U, ((s.filter (fun e => e.2 = j)).card : ℝ) +
      ∑ j ∈ univ.filter (fun j => ¬ (β * m ≤
        ((C.filter (fun e => e.1 ∈ S ∧ e.2 = j)).card : ℝ))),
        ((s.filter (fun e => e.2 = j)).card : ℝ) =
      ∑ j, ((s.filter (fun e => e.2 = j)).card : ℝ) := by
    rw [hU]
    exact sum_filter_add_sum_filter_not _ _ _
  have inU : ∑ j ∈ U, ((s.filter (fun e => e.2 = j)).card : ℝ) ≤
      ρ * S.card * U.card + z * (m : ℝ) ^ 2 := by
    have h := card_cols_eq_sum s U
    have e : s.filter (fun e => e.2 ∈ U) = C.filter (fun e => e.1 ∈ S ∧ e.2 ∈ U) := by
      rw [hs, filter_filter]
    rw [← Nat.cast_sum, ← h, e]
    exact hrect S U
  have outU : ∑ j ∈ univ.filter (fun j => ¬ (β * m ≤
      ((C.filter (fun e => e.1 ∈ S ∧ e.2 = j)).card : ℝ))),
        ((s.filter (fun e => e.2 = j)).card : ℝ) ≤ β * (m : ℝ) ^ 2 := by
    calc _ ≤ ∑ _j ∈ univ.filter (fun j => ¬ (β * m ≤
          ((C.filter (fun e => e.1 ∈ S ∧ e.2 = j)).card : ℝ))), β * (m : ℝ) := by
          apply sum_le_sum
          intro j hj
          rw [fib j]
          exact le_of_lt (not_le.1 (mem_filter.1 hj).2)
      _ ≤ ∑ _j : Fin m, β * (m : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro _ _ _; positivity
      _ = β * (m : ℝ) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

/-- Transposed form of `high_cols`: dense columns see many dense rows. -/
theorem high_rows (C : Finset (Cell m)) (S : Finset (Fin m)) {δ ρ z β : ℝ}
    (hβ : 0 ≤ β)
    (hdeg : ∀ i, δ * m ≤ ((C.filter (fun e => e.2 = i)).card : ℝ))
    (hrect : ∀ X Y : Finset (Fin m),
      ((C.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤
        ρ * X.card * Y.card + z * (m : ℝ) ^ 2) :
    (S.card : ℝ) * (δ * m) ≤
      ρ *
        (univ.filter (fun j => β * m ≤
          ((C.filter (fun e => e.1 = j ∧ e.2 ∈ S)).card : ℝ))).card * S.card +
      (z + β) * (m : ℝ) ^ 2 := by
  set s := C.filter (fun e => e.2 ∈ S) with hs
  set U := univ.filter (fun j => β * m ≤
          ((C.filter (fun e => e.1 = j ∧ e.2 ∈ S)).card : ℝ)) with hU
  have fib (j : Fin m) : s.filter (fun e => e.1 = j) =
      C.filter (fun e => e.1 = j ∧ e.2 ∈ S) := by
    rw [hs, filter_filter]
    apply filter_congr
    intro e _
    exact And.comm
  -- lower count by columns
  have low : (S.card : ℝ) * (δ * m) ≤ s.card := by
    rw [hs, card_cols_eq_sum, Nat.cast_sum]
    calc (S.card : ℝ) * (δ * m) = ∑ _i ∈ S, δ * m := by rw [sum_const, nsmul_eq_mul]
      _ ≤ _ := sum_le_sum (fun i _ => hdeg i)
  -- upper count by rows
  have total : (s.card : ℝ) = ∑ j, ((s.filter (fun e => e.1 = j)).card : ℝ) := by
    have h := card_rows_eq_sum s univ
    simp only [mem_univ, filter_true] at h
    rw [h, Nat.cast_sum]
  have split : ∑ j ∈ U, ((s.filter (fun e => e.1 = j)).card : ℝ) +
      ∑ j ∈ univ.filter (fun j => ¬ (β * m ≤
        ((C.filter (fun e => e.1 = j ∧ e.2 ∈ S)).card : ℝ))),
        ((s.filter (fun e => e.1 = j)).card : ℝ) =
      ∑ j, ((s.filter (fun e => e.1 = j)).card : ℝ) := by
    rw [hU]
    exact sum_filter_add_sum_filter_not _ _ _
  have inU : ∑ j ∈ U, ((s.filter (fun e => e.1 = j)).card : ℝ) ≤
      ρ * U.card * S.card + z * (m : ℝ) ^ 2 := by
    have h := card_rows_eq_sum s U
    have e : s.filter (fun e => e.1 ∈ U) = C.filter (fun e => e.1 ∈ U ∧ e.2 ∈ S) := by
      rw [hs, filter_filter]
      apply filter_congr
      intro e _
      exact And.comm
    rw [← Nat.cast_sum, ← h, e]
    exact hrect U S
  have outU : ∑ j ∈ univ.filter (fun j => ¬ (β * m ≤
      ((C.filter (fun e => e.1 = j ∧ e.2 ∈ S)).card : ℝ))),
        ((s.filter (fun e => e.1 = j)).card : ℝ) ≤ β * (m : ℝ) ^ 2 := by
    calc _ ≤ ∑ _j ∈ univ.filter (fun j => ¬ (β * m ≤
          ((C.filter (fun e => e.1 = j ∧ e.2 ∈ S)).card : ℝ))), β * (m : ℝ) := by
          apply sum_le_sum
          intro j hj
          rw [fib j]
          exact le_of_lt (not_le.1 (mem_filter.1 hj).2)
      _ ≤ ∑ _j : Fin m, β * (m : ℝ) := by
          apply sum_le_sum_of_subset_of_nonneg (filter_subset _ _)
          intro _ _ _; positivity
      _ = β * (m : ℝ) ^ 2 := by
          rw [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul]; ring
  linarith

end Frame

end Queens.Rounding
