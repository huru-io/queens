import Queens.Bounds.Rounding.Step

/-!
# Completion by repeated augmentation

Start from a rainbow partial packing `P0` and a set `R` of reserve cells. The
reserve cells never clash with the cells of `M0` (the main part of `P0`), are
dense in every row and column, and fill no rectangle much beyond a `ρ` share.
Under the numerical hypotheses below, repeated exchanges give a rainbow set of `m`
cells inside `P0 ∪ R`. Some original cells may be removed.

Every step adds four reserve cells and removes three cells, so the reserve
cells in use grow by at most four per step; the numerical hypotheses are
written for the worst case, when all `m - |P0|` steps have been made.
-/

namespace Queens.Rounding

open Finset

namespace Frame

variable {m : ℕ} {F : Frame m}

/-- Reserve cells of row `i` that clash with the current packing are few,
because only its reserve part can clash with them. -/
theorem clean_row (R P M0 : Finset (Cell m))
    (hsep : ∀ e ∈ R, ∀ f ∈ M0, ¬ F.Clash e f) (i : Fin m) :
    (R.filter (fun e => e.1 = i)).card ≤
      ((R.filter (fun e => ∀ f ∈ P, ¬ F.Clash e f)).filter (fun e => e.1 = i)).card +
        2 * (P \ M0).card := by
  classical
  have hsub : R.filter (fun e => e.1 = i) ⊆
      (R.filter (fun e => ∀ f ∈ P, ¬ F.Clash e f)).filter (fun e => e.1 = i) ∪
        (P \ M0).biUnion (fun f => R.filter (fun e => e.1 = i ∧ F.Clash e f)) := by
    intro e he
    obtain ⟨heR, hei⟩ := mem_filter.1 he
    by_cases hc : ∀ f ∈ P, ¬ F.Clash e f
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨heR, hc⟩, hei⟩)
    · push Not at hc
      obtain ⟨f, hfP, hcl⟩ := hc
      have hfM : f ∉ M0 := fun hf => hsep e heR f hf hcl
      exact mem_union_right _ (mem_biUnion.2
        ⟨f, mem_sdiff.2 ⟨hfP, hfM⟩, mem_filter.2 ⟨heR, hei, hcl⟩⟩)
  calc (R.filter (fun e => e.1 = i)).card
      ≤ _ := card_le_card hsub
    _ ≤ _ + _ := card_union_le _ _
    _ ≤ _ + ∑ f ∈ P \ M0, 2 := by
        gcongr
        exact card_biUnion_le.trans (sum_le_sum (fun f _ => F.clash_row_card R i f))
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

theorem clean_col (R P M0 : Finset (Cell m))
    (hsep : ∀ e ∈ R, ∀ f ∈ M0, ¬ F.Clash e f) (j : Fin m) :
    (R.filter (fun e => e.2 = j)).card ≤
      ((R.filter (fun e => ∀ f ∈ P, ¬ F.Clash e f)).filter (fun e => e.2 = j)).card +
        2 * (P \ M0).card := by
  classical
  have hsub : R.filter (fun e => e.2 = j) ⊆
      (R.filter (fun e => ∀ f ∈ P, ¬ F.Clash e f)).filter (fun e => e.2 = j) ∪
        (P \ M0).biUnion (fun f => R.filter (fun e => e.2 = j ∧ F.Clash e f)) := by
    intro e he
    obtain ⟨heR, hei⟩ := mem_filter.1 he
    by_cases hc : ∀ f ∈ P, ¬ F.Clash e f
    · exact mem_union_left _ (mem_filter.2 ⟨mem_filter.2 ⟨heR, hc⟩, hei⟩)
    · push Not at hc
      obtain ⟨f, hfP, hcl⟩ := hc
      have hfM : f ∉ M0 := fun hf => hsep e heR f hf hcl
      exact mem_union_right _ (mem_biUnion.2
        ⟨f, mem_sdiff.2 ⟨hfP, hfM⟩, mem_filter.2 ⟨heR, hei, hcl⟩⟩)
  calc (R.filter (fun e => e.2 = j)).card
      ≤ _ := card_le_card hsub
    _ ≤ _ + _ := card_union_le _ _
    _ ≤ _ + ∑ f ∈ P \ M0, 2 := by
        gcongr
        exact card_biUnion_le.trans (sum_le_sum (fun f _ => F.clash_col_card R j f))
    _ = _ := by rw [sum_const, smul_eq_mul, mul_comm]

/-- **Completion.** Numerical hypotheses, with `u0 = m - |P0|` and
`k0 = |P0 \ M0|`: reserve degrees at least `δ0 m`, and
`δ m ≤ δ0 m - 2 (k0 + 4 u0)`; `u0 ≤ η m`; the walk count `hwin`. -/
theorem complete {P0 R M0 : Finset (Cell m)} (hP0 : F.Rainbow P0)
    (hsep : ∀ e ∈ R, ∀ f ∈ M0, ¬ F.Clash e f)
    {δ0 δ ρ z β η θ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hzβ : 0 ≤ z + β)
    (hrow : ∀ i, δ0 * m ≤ ((R.filter (fun e => e.1 = i)).card : ℝ))
    (hcol : ∀ j, δ0 * m ≤ ((R.filter (fun e => e.2 = j)).card : ℝ))
    (hrect : ∀ X Y : Finset (Fin m),
      ((R.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤
        ρ * X.card * Y.card + z * (m : ℝ) ^ 2)
    (hδ : δ * m ≤ δ0 * m - 2 * (((P0 \ M0).card : ℝ) + 4 * ((m - P0.card : ℕ) : ℝ)))
    (hu : ((m - P0.card : ℕ) : ℝ) ≤ η * m)
    (hφ : 0 < δ - η)
    (hθ : θ * (ρ * (δ - η)) ≤ δ * (δ - η) - (z + β))
    (hwin : 15 < (2 * (θ - η) - 1) * β ^ 2 * m) :
    ∃ Q : Finset (Cell m), F.Rainbow Q ∧ Q.card = m ∧ Q ⊆ P0 ∪ R := by
  classical
  have hP0m : P0.card ≤ m := hP0.card_le
  suffices H : ∀ n : ℕ, ∀ P : Finset (Cell m), m - P.card = n → F.Rainbow P →
      P ⊆ P0 ∪ R → P0.card ≤ P.card →
      (P \ M0).card ≤ (P0 \ M0).card + 4 * (P.card - P0.card) →
      ∃ Q : Finset (Cell m), F.Rainbow Q ∧ Q.card = m ∧ Q ⊆ P0 ∪ R by
    exact H _ P0 rfl hP0 subset_union_left le_rfl (by simp)
  intro n
  induction n with
  | zero =>
    intro P hn hP hPs _ _
    exact ⟨P, hP, le_antisymm hP.card_le (by omega), hPs⟩
  | succ n ih =>
    intro P hn hP hPs hge hinv
    have hPm : P.card ≤ m := hP.card_le
    -- a free row and a free column
    obtain ⟨x, hxf⟩ : (univ \ P.image Prod.fst).Nonempty := by
      rw [← card_pos, card_free_rows hP]; omega
    obtain ⟨y, hyf⟩ : (univ \ P.image Prod.snd).Nonempty := by
      rw [← card_pos, card_free_cols hP]; omega
    have hx : ∀ f ∈ P, f.1 ≠ x := fun f hf h =>
      (mem_sdiff.1 hxf).2 (mem_image.2 ⟨f, hf, h⟩)
    have hy : ∀ f ∈ P, f.2 ≠ y := fun f hf h =>
      (mem_sdiff.1 hyf).2 (mem_image.2 ⟨f, hf, h⟩)
    -- the clean reserve cells
    set C := R.filter (fun e => ∀ f ∈ P, ¬ F.Clash e f) with hCd
    have hk : ((P \ M0).card : ℝ) ≤ (P0 \ M0).card + 4 * ((m - P0.card : ℕ) : ℝ) := by
      have : (P \ M0).card ≤ (P0 \ M0).card + 4 * (m - P0.card) :=
        hinv.trans (by omega)
      exact_mod_cast this
    have hCrow : ∀ i, δ * m ≤ ((C.filter (fun e => e.1 = i)).card : ℝ) := by
      intro i
      have h1 : ((R.filter (fun e => e.1 = i)).card : ℝ) ≤
          (C.filter (fun e => e.1 = i)).card + 2 * (P \ M0).card := by
        exact_mod_cast clean_row R P M0 hsep i
      linarith [hrow i]
    have hCcol : ∀ j, δ * m ≤ ((C.filter (fun e => e.2 = j)).card : ℝ) := by
      intro j
      have h1 : ((R.filter (fun e => e.2 = j)).card : ℝ) ≤
          (C.filter (fun e => e.2 = j)).card + 2 * (P \ M0).card := by
        exact_mod_cast clean_col R P M0 hsep j
      linarith [hcol j]
    have hCrect : ∀ X Y : Finset (Fin m),
        ((C.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤
          ρ * X.card * Y.card + z * (m : ℝ) ^ 2 := by
      intro X Y
      refine le_trans ?_ (hrect X Y)
      exact_mod_cast card_le_card (filter_subset_filter _ (filter_subset _ R))
    have hu' : ((m - P.card : ℕ) : ℝ) ≤ η * m := by
      have : m - P.card ≤ m - P0.card := by omega
      exact le_trans (by exact_mod_cast this) hu
    obtain ⟨t, ht, hgood⟩ := exists_walk (F := F) (x := x) (y := y) hP hβ hρ hzβ
      hCrow hCcol hCrect hu' hφ hθ hwin
    have hCclean : ∀ e ∈ C, ∀ f ∈ P, ¬ F.Clash e f := fun e he => (mem_filter.1 he).2
    obtain ⟨hP', hcard', hsub'⟩ := augment_step hP hCclean hx hy ht hgood
    refine ih (augment x y P t) (by omega) hP' ?_ (by omega) ?_
    · refine hsub'.trans (union_subset hPs ?_)
      exact (filter_subset _ R).trans subset_union_right
    · -- reserve part grows by at most four
      have hs : augment x y P t \ M0 ⊆ (P \ M0) ∪ newCells x y t := by
        intro e he
        obtain ⟨he1, he2⟩ := mem_sdiff.1 he
        rcases mem_union.1 he1 with h | h
        · exact mem_union_left _ (mem_sdiff.2 ⟨(mem_sdiff.1 h).1, he2⟩)
        · exact mem_union_right _ h
      have h4 : (newCells x y t).card ≤ 4 := card_le_four
      have := (card_le_card hs).trans (card_union_le _ _)
      rw [hcard']
      omega

end Frame

end Queens.Rounding
