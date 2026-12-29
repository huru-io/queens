import Queens.Bounds.Rounding.PackRun
import Queens.Bounds.Rounding.Complete
import Queens.Bounds.Rounding.SplitFrame
import Mathlib.Analysis.SpecialFunctions.Exp

/-!
# The rounding theorem on a frame

This file joins the three blocks. A frame's cells carry four labels (row,
column, sum and difference diagonal), which makes them a linear system for the
packing block. Given allowed cells `E` with weights in `[0, 1]`, whose row and
column sums are close to a common target `T` and whose diagonal sums stay
below `(1 - p)² T`, the split block separates main and reserve cells, the
packing block finds a large rainbow set inside the main cells, and the
augmentation block completes it with reserve cells to a full rainbow set of
`m` cells. All numerical conditions are explicit hypotheses.
-/

namespace Queens.Rounding

open Finset

set_option linter.unusedSectionVars false

/-- For positive `m`, nonnegative `Φ0, C` and `j ≤ m`, the recursion bound at step
`j` is at most `exp(C) · (Φ0 + C m²)`. -/
theorem Lin.Bseq_le (Φ0 C : ℝ) (m : ℕ) (hm : 0 < m) (hΦ : 0 ≤ Φ0) (hC : 0 ≤ C) (j : ℕ)
    (hj : j ≤ m) : Lin.Bseq Φ0 C m j ≤ Real.exp C * (Φ0 + C * (m : ℝ) ^ 2) := by
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hq : (1 : ℝ) ≤ 1 + C / m := by
    have : 0 ≤ C / m := by positivity
    linarith
  have key : ∀ i, Lin.Bseq Φ0 C m i ≤ (1 + C / m) ^ i * (Φ0 + i * (C * m)) := by
    intro i
    induction i with
    | zero => simp [Lin.Bseq]
    | succ i ih =>
      have h1 : (1 : ℝ) ≤ (1 + C / m) ^ (i + 1) := one_le_pow₀ hq
      have hCm : 0 ≤ C * m := by positivity
      calc Lin.Bseq Φ0 C m (i + 1) = (1 + C / m) * Lin.Bseq Φ0 C m i + C * m := rfl
        _ ≤ (1 + C / m) * ((1 + C / m) ^ i * (Φ0 + i * (C * m))) + C * m := by
            gcongr
        _ = (1 + C / m) ^ (i + 1) * (Φ0 + i * (C * m)) + C * m := by ring
        _ ≤ (1 + C / m) ^ (i + 1) * (Φ0 + i * (C * m)) + (1 + C / m) ^ (i + 1) * (C * m) := by
            nlinarith
        _ = (1 + C / m) ^ (i + 1) * (Φ0 + ((i + 1 : ℕ) : ℝ) * (C * m)) := by push_cast; ring
  have hpow : (1 + C / m) ^ j ≤ Real.exp C := by
    calc (1 + C / m) ^ j ≤ (1 + C / m) ^ m := pow_le_pow_right₀ hq hj
      _ ≤ (Real.exp (C / m)) ^ m := by
          gcongr
          have := Real.add_one_le_exp (C / m); linarith
      _ = Real.exp C := by rw [← Real.exp_nat_mul]; congr 1; field_simp
  have hj' : (j : ℝ) ≤ m := by exact_mod_cast hj
  have hin : 0 ≤ Φ0 + j * (C * m) := by positivity
  calc Lin.Bseq Φ0 C m j ≤ (1 + C / m) ^ j * (Φ0 + j * (C * m)) := key j
    _ ≤ Real.exp C * (Φ0 + j * (C * m)) := by gcongr
    _ ≤ Real.exp C * (Φ0 + C * (m : ℝ) ^ 2) := by
        have h2 : (j : ℝ) * (C * m) ≤ C * (m : ℝ) ^ 2 := by
          nlinarith [mul_le_mul_of_nonneg_right hj' (by positivity : (0:ℝ) ≤ C * m)]
        exact mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos C).le

namespace Frame

variable {m : ℕ} (F : Frame m)

/-- The four label values of a cell. -/
def val (e : Cell m) : Fin 4 → ℤ := ![F.r e.1, F.c e.2, F.sm e, F.df e]

/-- Frame cells as a linear system with labels `(kind, value)`. -/
def lin : Lin (Cell m) (Fin 4 × ℤ) where
  lab e k := (k, F.val e k)
  kind v := v.1
  kind_lab _ _ := rfl
  lin e f k k' hk h h' := by
    simp only [Prod.mk.injEq, true_and] at h h'
    obtain ⟨e1, e2⟩ := e
    obtain ⟨f1, f2⟩ := f
    have key : F.r e1 = F.r f1 ∧ F.c e2 = F.c f2 := by
      fin_cases k <;> fin_cases k' <;>
        simp_all [val, sm, df] <;> omega
    rw [F.r_inj key.1, F.c_inj key.2]

theorem mem_labs {e : Cell m} {v : Fin 4 × ℤ} : v ∈ F.lin.labs e ↔ v.2 = F.val e v.1 := by
  rw [Lin.mem_labs]
  constructor
  · rintro ⟨k, rfl⟩; rfl
  · intro h; exact ⟨v.1, by rw [show F.lin.lab e v.1 = (v.1, F.val e v.1) from rfl, ← h]⟩

theorem row_mem {e : Cell m} {i : Fin m} : ((0 : Fin 4), F.r i) ∈ F.lin.labs e ↔ e.1 = i := by
  rw [mem_labs]; simp only [val]
  exact ⟨fun h => F.r_inj (by simpa using h.symm), fun h => by simp [h]⟩

theorem col_mem {e : Cell m} {j : Fin m} : ((1 : Fin 4), F.c j) ∈ F.lin.labs e ↔ e.2 = j := by
  rw [mem_labs]; simp only [val]
  exact ⟨fun h => F.c_inj (by simpa using h.symm), fun h => by simp [h]⟩

theorem sm_mem {e : Cell m} {d : ℤ} : ((2 : Fin 4), d) ∈ F.lin.labs e ↔ F.sm e = d := by
  rw [mem_labs]; simp only [val]; exact ⟨fun h => by simpa using h.symm, fun h => by simp [h]⟩

theorem df_mem {e : Cell m} {d : ℤ} : ((3 : Fin 4), d) ∈ F.lin.labs e ↔ F.df e = d := by
  rw [mem_labs]; simp only [val]; exact ⟨fun h => by simpa using h.symm, fun h => by simp [h]⟩

/-- Label-disjoint cells are compatible. -/
theorem compat_of_disjoint {e f : Cell m} (h : Disjoint (F.lin.labs e) (F.lin.labs f)) :
    F.Compat e f := by
  refine ⟨fun h1 => ?_, fun h2 => ?_, fun hc => ?_⟩
  · exact disjoint_left.1 h ((F.row_mem).2 rfl) ((F.row_mem).2 h1.symm)
  · exact disjoint_left.1 h ((F.col_mem).2 rfl) ((F.col_mem).2 h2.symm)
  · rcases hc with hs | hd
    · exact disjoint_left.1 h ((F.sm_mem).2 rfl) ((F.sm_mem).2 hs.symm)
    · exact disjoint_left.1 h ((F.df_mem).2 rfl) ((F.df_mem).2 hd.symm)

/-- Every label lies on at most `m` cells. -/
theorem card_label_le (A : Finset (Cell m)) (v : Fin 4 × ℤ) :
    #(A.filter (fun f => v ∈ F.lin.labs f)) ≤ m := by
  classical
  by_cases hv : v.1 = 0
  · have : Set.InjOn (fun f : Cell m => f.2) (A.filter (fun f => v ∈ F.lin.labs f)) := by
      intro f hf g hg hfg
      simp only [coe_filter, Set.mem_ofPred_eq] at hf hg
      exact Lin.eq_of_two (u := v) (u' := ((1 : Fin 4), F.c f.2))
        (by intro h; rw [h] at hv; simp at hv)
        hf.2 ((F.col_mem).2 rfl) hg.2 ((F.col_mem).2 (by simpa using hfg.symm))
    have := card_le_card_of_injOn _ (fun _ _ => mem_univ _) this
    simpa using this
  · have : Set.InjOn (fun f : Cell m => f.1) (A.filter (fun f => v ∈ F.lin.labs f)) := by
      intro f hf g hg hfg
      simp only [coe_filter, Set.mem_ofPred_eq] at hf hg
      exact Lin.eq_of_two (u := v) (u' := ((0 : Fin 4), F.r f.1))
        (by intro h; rw [h] at hv; exact hv rfl)
        hf.2 ((F.row_mem).2 rfl) hg.2 ((F.row_mem).2 (by simpa using hfg.symm))
    have := card_le_card_of_injOn _ (fun _ _ => mem_univ _) this
    simpa using this

/-- Degrees ignore zero-weight cells. -/
theorem deg_pos (A : Finset (Cell m)) (w : Cell m → ℝ) (hw : ∀ e ∈ A, 0 ≤ w e)
    (v : Fin 4 × ℤ) : F.lin.deg w (A.filter (fun e => 0 < w e)) v = F.lin.deg w A v := by
  unfold Lin.deg
  rw [filter_comm]
  refine sum_filter_of_ne fun x hx hne => ?_
  exact lt_of_le_of_ne (hw x (mem_filter.1 hx).1) (Ne.symm hne)

theorem deg_row (A : Finset (Cell m)) (w : Cell m → ℝ) (i : Fin m) :
    F.lin.deg w A ((0 : Fin 4), F.r i) = ∑ e ∈ A.filter (fun e => e.1 = i), w e := by
  unfold Lin.deg; congr 1; exact filter_congr fun e _ => F.row_mem

theorem deg_col (A : Finset (Cell m)) (w : Cell m → ℝ) (j : Fin m) :
    F.lin.deg w A ((1 : Fin 4), F.c j) = ∑ e ∈ A.filter (fun e => e.2 = j), w e := by
  unfold Lin.deg; congr 1; exact filter_congr fun e _ => F.col_mem

theorem deg_sm (A : Finset (Cell m)) (w : Cell m → ℝ) (d : ℤ) :
    F.lin.deg w A ((2 : Fin 4), d) = ∑ e ∈ A.filter (fun e => F.sm e = d), w e := by
  unfold Lin.deg; congr 1; exact filter_congr fun e _ => F.sm_mem

theorem deg_df (A : Finset (Cell m)) (w : Cell m → ℝ) (d : ℤ) :
    F.lin.deg w A ((3 : Fin 4), d) = ∑ e ∈ A.filter (fun e => F.df e = d), w e := by
  unfold Lin.deg; congr 1; exact filter_congr fun e _ => F.df_mem

/-- The axis labels of a frame. -/
def axes : Finset (Fin 4 × ℤ) :=
  univ.image (fun i : Fin m => ((0 : Fin 4), F.r i)) ∪ univ.image (fun j : Fin m => ((1 : Fin 4), F.c j))

theorem axes_kind (v : Fin 4 × ℤ) (hv : v ∈ F.axes) : v.1 = 0 ∨ v.1 = 1 := by
  simp only [axes, mem_union, mem_image, mem_univ, true_and] at hv
  rcases hv with ⟨i, rfl⟩ | ⟨j, rfl⟩ <;> simp

theorem axes_rows : F.axes.filter (fun v => F.lin.kind v = 0) =
    univ.image (fun i : Fin m => ((0 : Fin 4), F.r i)) := by
  ext v
  simp only [axes, mem_filter, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, h⟩
    · exact ⟨i, rfl⟩
    · exact absurd h (by simp [lin])
  · rintro ⟨i, rfl⟩; exact ⟨Or.inl ⟨i, rfl⟩, rfl⟩

theorem axes_cols : F.axes.filter (fun v => F.lin.kind v = 1) =
    univ.image (fun j : Fin m => ((1 : Fin 4), F.c j)) := by
  ext v
  simp only [axes, mem_filter, mem_union, mem_image, mem_univ, true_and]
  constructor
  · rintro ⟨⟨i, rfl⟩ | ⟨j, rfl⟩, h⟩
    · exact absurd h (by simp [lin])
    · exact ⟨j, rfl⟩
  · rintro ⟨j, rfl⟩; exact ⟨Or.inr ⟨j, rfl⟩, rfl⟩

theorem card_rows : #(univ.image (fun i : Fin m => ((0 : Fin 4), F.r i))) = m := by
  rw [card_image_of_injective _ (fun a b h => F.r_inj (by simpa using h))]; simp

theorem card_cols : #(univ.image (fun j : Fin m => ((1 : Fin 4), F.c j))) = m := by
  rw [card_image_of_injective _ (fun a b h => F.c_inj (by simpa using h))]; simp

theorem lab_axes (f : Cell m) : F.lin.lab f 0 ∈ F.axes ∧ F.lin.lab f 1 ∈ F.axes := by
  constructor
  · exact mem_union_left _ (mem_image.2 ⟨f.1, mem_univ _, rfl⟩)
  · exact mem_union_right _ (mem_image.2 ⟨f.2, mem_univ _, rfl⟩)

set_option maxHeartbeats 1000000 in
/-- **Rounding on a frame.** Weights in `[0, 1]` on allowed cells, with row and
column sums within `ℓ` of `T`, diagonal sums at most `(1 - p)² T`, and allowed
cells dense in every row and column, give `m` mutually compatible allowed
cells, provided the explicit numerical conditions hold. -/
theorem round (E : Finset (Cell m)) (w : Cell m → ℝ) (hw : ∀ e ∈ E, 0 ≤ w e ∧ w e ≤ 1)
    (hm : 0 < m) {T p ε ℓ γ : ℝ} (hT : 0 ≤ T) (hp0 : 0 < p) (hp1 : p ≤ 1) (hε : 0 ≤ ε)
    (hε4 : 16 * (m : ℝ) ^ 3 ≤ ε ^ 4) (hD0 : (1 - p) ^ 2 * T ≤ m)
    (hErow : ∀ i, (1 / 2 + γ) * m ≤ (#(E.filter (fun e => e.1 = i)) : ℝ))
    (hEcol : ∀ j, (1 / 2 + γ) * m ≤ (#(E.filter (fun e => e.2 = j)) : ℝ))
    (hrow : ∀ i, |∑ e ∈ E.filter (fun e => e.1 = i), w e - T| ≤ ℓ)
    (hcol : ∀ j, |∑ e ∈ E.filter (fun e => e.2 = j), w e - T| ≤ ℓ)
    (hsm : ∀ d, ∑ e ∈ E.filter (fun e => F.sm e = d), w e ≤ (1 - p) ^ 2 * T)
    (hdf : ∀ d, ∑ e ∈ E.filter (fun e => F.df e = d), w e ≤ (1 - p) ^ 2 * T)
    {η κ lam K C : ℝ} (hκ0 : 0 < κ) (hK : 2 + 2 / κ ≤ K) (hlam : 0 < lam)
    (hC1 : 17 * K ≤ C * lam) (hC2 : 16 * K + 15 ≤ C * lam)
    (hη : ∀ s : ℕ, η * m ≤ s → s ≤ m → 1 ≤ s ∧
      κ * m ≤ (1 - p) ^ 2 * T / (m : ℝ) ^ 3 * ((s : ℝ) - 1) ^ 3 ∧
      2 * lam * (m : ℝ) ^ 2 ≤ (1 - p) ^ 2 * T / (m : ℝ) ^ 3 * (s : ℝ) ^ 4)
    (hexp : Real.exp C * (2 * (m : ℝ) ^ 2 * (ℓ + 2 * ε) + C * (m : ℝ) ^ 2) ≤ lam ^ 2 * (m : ℝ) ^ 3)
    {δ0 δ z β θ : ℝ} (hβ : 0 ≤ β) (hzβ : 0 ≤ z + β)
    (hδ0 : δ0 * m ≤ p ^ 2 * ((1 / 2 + γ) * m) - 2 * ε)
    (hz : 2 * (ε * m) ≤ z * (m : ℝ) ^ 2)
    (hδ : δ ≤ δ0 - 8 * η) (hφ : 0 < δ - η)
    (hθ : θ * (p ^ 2 * (δ - η)) ≤ δ * (δ - η) - (z + β))
    (hwin : 15 < (2 * (θ - η) - 1) * β ^ 2 * m) :
    ∃ Q : Finset (Cell m), F.Rainbow Q ∧ #Q = m ∧ Q ⊆ E := by
  classical
  have hm' : (0 : ℝ) < m := by exact_mod_cast hm
  have hu1 : ∀ e ∈ E, |w e| ≤ 1 := fun e he => by
    rw [abs_le]; exact ⟨by linarith [(hw e he).1], (hw e he).2⟩
  obtain ⟨M, R, hME, hRE, hsep, hMr, hMc, hRr, hRc, hRrect⟩ :=
    F.split E w hu1 hp0.le hp1 hε hε4
  set D0 := (1 - p) ^ 2 * T with hD0def
  have hD00 : 0 ≤ D0 := by positivity
  set a := D0 / (m : ℝ) ^ 3 with hadef
  have ham3 : a * (m : ℝ) ^ 3 = D0 := by rw [hadef]; field_simp
  have hℓ : 0 ≤ ℓ := le_trans (abs_nonneg _) (hrow ⟨0, hm⟩)
  set G := F.lin
  set M0 := M.filter (fun e => 0 < w e) with hM0
  have hM0E : M0 ⊆ E := (filter_subset _ _).trans hME
  have hwM : ∀ e ∈ M, 0 ≤ w e := fun e he => (hw e (hME he)).1
  have hw0 : ∀ f ∈ M0, 0 < w f ∧ w f ≤ 1 := fun f hf =>
    ⟨(mem_filter.1 hf).2, (hw f (hM0E hf)).2⟩
  set Ax0 := F.axes
  set U := Ax0 ∪ M0.biUnion (fun f => G.labs f)
  have hcnt : ∀ v, #(M0.filter (fun f => v ∈ G.labs f)) ≤ m := fun v => F.card_label_le M0 v
  have hdeg : ∀ v, G.deg w M0 v ≤ m := Lin.deg_le_count M0 M0 subset_rfl m hw0 hcnt
  have hdeg0 : ∀ v, 0 ≤ G.deg w M0 v := fun v =>
    Lin.deg_nonneg (G := G) (w := w) M0 v (fun f hf => (hw0 f hf).1.le)
  -- errors on axes
  have hrowM : ∀ i, |G.deg w M0 ((0 : Fin 4), F.r i) - D0| ≤ ℓ + 2 * ε := by
    intro i
    rw [F.deg_pos M w hwM, F.deg_row]
    have h1 := hMr i
    have h2 := hrow i
    have hq : (1 - p) ^ 2 ≤ 1 := by nlinarith
    have hq0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
    have h3 := abs_sub_le (∑ e ∈ M.filter (fun e => e.1 = i), w e)
      ((1 - p) ^ 2 * ∑ e ∈ E.filter (fun e => e.1 = i), w e) D0
    have h4 : |(1 - p) ^ 2 * ∑ e ∈ E.filter (fun e => e.1 = i), w e - D0| ≤ ℓ := by
      rw [hD0def, ← mul_sub, abs_mul, abs_of_nonneg hq0]
      calc (1 - p) ^ 2 * |∑ e ∈ E.filter (fun e => e.1 = i), w e - T| ≤ 1 * ℓ :=
            mul_le_mul hq h2 (abs_nonneg _) zero_le_one
        _ = ℓ := one_mul _
    linarith
  have hcolM : ∀ j, |G.deg w M0 ((1 : Fin 4), F.c j) - D0| ≤ ℓ + 2 * ε := by
    intro j
    rw [F.deg_pos M w hwM, F.deg_col]
    have h1 := hMc j
    have h2 := hcol j
    have hq : (1 - p) ^ 2 ≤ 1 := by nlinarith
    have hq0 : 0 ≤ (1 - p) ^ 2 := sq_nonneg _
    have h3 := abs_sub_le (∑ e ∈ M.filter (fun e => e.2 = j), w e)
      ((1 - p) ^ 2 * ∑ e ∈ E.filter (fun e => e.2 = j), w e) D0
    have h4 : |(1 - p) ^ 2 * ∑ e ∈ E.filter (fun e => e.2 = j), w e - D0| ≤ ℓ := by
      rw [hD0def, ← mul_sub, abs_mul, abs_of_nonneg hq0]
      calc (1 - p) ^ 2 * |∑ e ∈ E.filter (fun e => e.2 = j), w e - T| ≤ 1 * ℓ :=
            mul_le_mul hq h2 (abs_nonneg _) zero_le_one
        _ = ℓ := one_mul _
    linarith
  -- off the axes the error vanishes
  have hoff : ∀ v ∈ U, v ∉ Ax0 → G.eps w M0 Ax0 D0 v = 0 := by
    intro v hv hvA
    have hk : v.1 = 2 ∨ v.1 = 3 := by
      simp only [U, mem_union, mem_biUnion] at hv
      rcases hv with hv | ⟨f, hf, hvf⟩
      · exact absurd hv hvA
      · obtain ⟨k, rfl⟩ := Lin.mem_labs.1 hvf
        fin_cases k
        · exact absurd (F.lab_axes f).1 hvA
        · exact absurd (F.lab_axes f).2 hvA
        · exact Or.inl rfl
        · exact Or.inr rfl
    refine Lin.eps_eq_zero hvA le_rfl ?_
    obtain ⟨k, d⟩ := v
    simp only at hk
    rcases hk with rfl | rfl
    · rw [F.deg_pos M w hwM, F.deg_sm]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hME)
        fun e he _ => (hw e (mem_filter.1 he).1).1).trans (hsm d)
    · rw [F.deg_pos M w hwM, F.deg_df]
      exact (sum_le_sum_of_subset_of_nonneg (filter_subset_filter _ hME)
        fun e he _ => (hw e (mem_filter.1 he).1).1).trans (hdf d)
  have habs : ∀ v ∈ U, |G.eps w M0 Ax0 D0 v| ≤ m := by
    intro v hv
    by_cases hvA : v ∈ Ax0
    · rw [Lin.eps_of_mem hvA, abs_le]
      constructor <;> linarith [hdeg v, hdeg0 v]
    · rw [hoff v hv hvA]; simp
  have hsumAx : ∑ v ∈ Ax0, |G.eps w M0 Ax0 D0 v| ≤ 2 * m * (ℓ + 2 * ε) := by
    have hdisj : Disjoint (univ.image (fun i : Fin m => ((0 : Fin 4), F.r i)))
        (univ.image (fun j : Fin m => ((1 : Fin 4), F.c j))) := by
      rw [disjoint_left]; intro v h1 h2
      simp only [mem_image, mem_univ, true_and] at h1 h2
      obtain ⟨i, rfl⟩ := h1; obtain ⟨j, hj⟩ := h2
      exact absurd (congrArg Prod.fst hj) (by simp)
    have key : ∑ v ∈ Ax0, |G.eps w M0 Ax0 D0 v| =
        ∑ i : Fin m, |G.eps w M0 Ax0 D0 ((0 : Fin 4), F.r i)| +
          ∑ j : Fin m, |G.eps w M0 Ax0 D0 ((1 : Fin 4), F.c j)| := by
      have h := sum_union hdisj (f := fun v => |G.eps w M0 Ax0 D0 v|)
      rw [sum_image (fun a _ b _ h => F.r_inj (by simpa using h)),
        sum_image (fun a _ b _ h => F.c_inj (by simpa using h))] at h
      exact h
    rw [key]
    have e1 : ∑ i : Fin m, |G.eps w M0 F.axes D0 ((0 : Fin 4), F.r i)| ≤ m * (ℓ + 2 * ε) := by
      calc _ ≤ ∑ _i : Fin m, (ℓ + 2 * ε) := sum_le_sum fun i _ => by
              rw [Lin.eps_of_mem (show ((0 : Fin 4), F.r i) ∈ F.axes from
                mem_union_left _ (mem_image.2 ⟨i, mem_univ _, rfl⟩))]
              exact hrowM i
        _ = m * (ℓ + 2 * ε) := by simp; ring
    have e2 : ∑ j : Fin m, |G.eps w M0 F.axes D0 ((1 : Fin 4), F.c j)| ≤ m * (ℓ + 2 * ε) := by
      calc _ ≤ ∑ _j : Fin m, (ℓ + 2 * ε) := sum_le_sum fun j _ => by
              rw [Lin.eps_of_mem (show ((1 : Fin 4), F.c j) ∈ F.axes from
                mem_union_right _ (mem_image.2 ⟨j, mem_univ _, rfl⟩))]
              exact hcolM j
        _ = m * (ℓ + 2 * ε) := by simp; ring
    linarith
  have hΦ0 : G.Phi w U M0 Ax0 D0 ≤ 2 * (m : ℝ) ^ 2 * (ℓ + 2 * ε) := by
    unfold Lin.Phi
    have hsplit : ∑ v ∈ U, (G.eps w M0 Ax0 D0 v) ^ 2 = ∑ v ∈ Ax0, (G.eps w M0 Ax0 D0 v) ^ 2 := by
      symm
      refine sum_subset subset_union_left fun v hv hvA => ?_
      rw [hoff v hv hvA]; simp
    rw [hsplit]
    calc ∑ v ∈ Ax0, (G.eps w M0 Ax0 D0 v) ^ 2 ≤ ∑ v ∈ Ax0, m * |G.eps w M0 Ax0 D0 v| :=
          sum_le_sum fun v hv => by
            have := habs v (mem_union_left _ hv)
            rw [← sq_abs]; nlinarith [abs_nonneg (G.eps w M0 Ax0 D0 v)]
      _ = m * ∑ v ∈ Ax0, |G.eps w M0 Ax0 D0 v| := by rw [mul_sum]
      _ ≤ m * (2 * m * (ℓ + 2 * ε)) := by gcongr
      _ = 2 * (m : ℝ) ^ 2 * (ℓ + 2 * ε) := by ring
  have hΦ00 : 0 ≤ G.Phi w U M0 Ax0 D0 := sum_nonneg fun _ _ => sq_nonneg _
  have hC0 : 0 ≤ C := by
    have : 0 < C * lam := by
      have : 0 ≤ K := le_trans (by positivity) hK
      linarith
    exact (pos_of_mul_pos_left this hlam.le).le
  -- the packing block
  obtain ⟨P, hPM, hPdisj, hPcard⟩ := Lin.pack (G := G) (w := w) U M0 Ax0 m a η κ lam K C
    (fun f hf => subset_union_right.trans' (subset_biUnion_of_mem _ hf))
    hw0 hcnt subset_union_left (fun v hv => F.axes_kind v hv)
    (by rw [show Ax0 = F.axes from rfl, F.axes_rows, F.card_rows])
    (by rw [show Ax0 = F.axes from rfl, F.axes_cols, F.card_cols])
    (fun f _ => F.lab_axes f) (by positivity) (by rw [hadef]; field_simp; nlinarith)
    hκ0 hK hlam hC1 hC2 (by simpa [hadef] using hη)
    (fun j hj => by
      rw [ham3]
      exact (Lin.Bseq_le _ C m hm hΦ00 hC0 j hj).trans
        (le_trans (mul_le_mul_of_nonneg_left (by linarith) (Real.exp_pos C).le) hexp))
  have hPR : F.Rainbow P := by
    intro e he f hf hne
    exact F.compat_of_disjoint (hPdisj e he f hf hne)
  have hPm : #P ≤ m := hPR.card_le
  have hcast : (((m - #P : ℕ)) : ℝ) = m - #P := by rw [Nat.cast_sub hPm]
  have hPM' : P ⊆ M := hPM.trans (filter_subset _ _)
  have hdiff : P \ M = ∅ := sdiff_eq_empty_iff_subset.2 hPM'
  obtain ⟨Q, hQ, hQc, hQs⟩ := F.complete (P0 := P) (R := R) (M0 := M) hPR (fun e he f hf h => hsep f hf e he ((F.clash_comm).1 h))
    (δ0 := δ0) (δ := δ) (ρ := p ^ 2) (z := z) (β := β) (η := η) (θ := θ) hβ (by positivity) hzβ
    (fun i => by
      have h := hRr i; rw [abs_le] at h
      have := hErow i
      nlinarith [sq_nonneg p])
    (fun j => by
      have h := hRc j; rw [abs_le] at h
      have := hEcol j
      nlinarith [sq_nonneg p])
    (fun X Y => by
      have h := hRrect X Y; rw [abs_le] at h
      have hc : (#(E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)) : ℝ) ≤ #X * #Y := by
        have : E.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y) ⊆ X ×ˢ Y := fun e he => by
          simp only [mem_filter] at he; exact mem_product.2 he.2
        have := card_le_card this; rw [card_product] at this; exact_mod_cast this
      nlinarith [sq_nonneg p])
    (by rw [hdiff, card_empty, hcast]; push_cast; nlinarith)
    (by rw [hcast]; linarith) hφ hθ hwin
  exact ⟨Q, hQ, hQc, hQs.trans (union_subset (hPM.trans hM0E) hRE)⟩

end Frame

end Queens.Rounding
