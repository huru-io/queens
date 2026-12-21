import Queens.Bounds.Rounding.Split

/-!
# The two-phase split on a frame

Sum labels first, then difference labels. The result: main cells `M` and
reserve cells `R` inside the allowed cells `E`, sharing no diagonal of either
family, with main line weights near `(1 - p)²` of the original, reserve line
counts near `p²` of the original, and reserve rectangles near `p²` of the
original. Errors are stated with any `ε ≥ 0` with `16 m³ ≤ ε⁴`.
-/

namespace Queens.Rounding

open Finset

namespace Frame

variable {m : ℕ} (F : Frame m)

/-- Sum labels, as a finite type. -/
abbrev SumLab := {z : ℤ // z ∈ (univ : Finset (Cell m)).image F.sm}
/-- Difference labels, as a finite type. -/
abbrev DifLab := {z : ℤ // z ∈ (univ : Finset (Cell m)).image F.df}

theorem rect_sum (i i' j j' : Fin m) (hi : i ≠ i') (hj : j ≠ j') :
    ∃ t0 : Fin 4, ∀ t, t ≠ t0 → F.sm (corner i i' j j' t) ≠ F.sm (corner i i' j j' t0) := by
  have hr : F.r i ≠ F.r i' := fun h => hi (F.r_inj h)
  have hc : F.c j ≠ F.c j' := fun h => hj (F.c_inj h)
  rcases lt_or_gt_of_ne hr with h1 | h1 <;> rcases lt_or_gt_of_ne hc with h2 | h2
  · refine ⟨3, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, sm] at ht ⊢ <;> omega
  · refine ⟨1, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, sm] at ht ⊢ <;> omega
  · refine ⟨2, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, sm] at ht ⊢ <;> omega
  · refine ⟨0, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, sm] at ht ⊢ <;> omega

theorem rect_dif (i i' j j' : Fin m) (hi : i ≠ i') (hj : j ≠ j') :
    ∃ t0 : Fin 4, ∀ t, t ≠ t0 → F.df (corner i i' j j' t) ≠ F.df (corner i i' j j' t0) := by
  have hr : F.r i ≠ F.r i' := fun h => hi (F.r_inj h)
  have hc : F.c j ≠ F.c j' := fun h => hj (F.c_inj h)
  rcases lt_or_gt_of_ne hr with h1 | h1 <;> rcases lt_or_gt_of_ne hc with h2 | h2
  · refine ⟨1, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, df] at ht ⊢ <;> omega
  · refine ⟨3, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, df] at ht ⊢ <;> omega
  · refine ⟨0, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, df] at ht ⊢ <;> omega
  · refine ⟨2, fun t ht => ?_⟩
    fin_cases t <;> simp [corner, df] at ht ⊢ <;> omega

/-- Sum labels as a label family. -/
def sumLabels : Labels m F.SumLab where
  lab e := ⟨F.sm e, mem_image_of_mem _ (mem_univ e)⟩
  row_inj e f h1 h2 := by
    have h : F.sm e = F.sm f := congrArg Subtype.val h2
    simp only [sm] at h
    rw [h1] at h
    exact Prod.ext h1 (F.c_inj (by linarith))
  col_inj e f h1 h2 := by
    have h : F.sm e = F.sm f := congrArg Subtype.val h2
    simp only [sm] at h
    rw [h1] at h
    exact Prod.ext (F.r_inj (by linarith)) h1
  rect i i' j j' hi hj := by
    obtain ⟨t0, ht⟩ := F.rect_sum i i' j j' hi hj
    exact ⟨t0, fun t h1 h2 => ht t h1 (congrArg Subtype.val h2)⟩

/-- Difference labels as a label family. -/
def difLabels : Labels m F.DifLab where
  lab e := ⟨F.df e, mem_image_of_mem _ (mem_univ e)⟩
  row_inj e f h1 h2 := by
    have h : F.df e = F.df f := congrArg Subtype.val h2
    simp only [df] at h
    rw [h1] at h
    exact Prod.ext h1 (F.c_inj (by linarith))
  col_inj e f h1 h2 := by
    have h : F.df e = F.df f := congrArg Subtype.val h2
    simp only [df] at h
    rw [h1] at h
    exact Prod.ext (F.r_inj (by linarith)) h1
  rect i i' j j' hi hj := by
    obtain ⟨t0, ht⟩ := F.rect_dif i i' j j' hi hj
    exact ⟨t0, fun t h1 h2 => ht t h1 (congrArg Subtype.val h2)⟩

end Frame

/-- From a fourth-power bound to an absolute bound. -/
theorem abs_le_of_pow4 {a B ε : ℝ} (h : a ^ 4 ≤ B) (hB : B ≤ ε ^ 4) (hε : 0 ≤ ε) :
    |a| ≤ ε := by
  have h' : |a| ^ 4 ≤ ε ^ 4 := by
    rw [show |a| ^ 4 = a ^ 4 by rw [show (4 : ℕ) = 2 * 2 from rfl, pow_mul, sq_abs, ← pow_mul]]
    linarith
  exact (pow_le_pow_iff_left₀ (abs_nonneg a) hε (by norm_num)).1 h'

theorem two_step {w0 w1 w2 q ε : ℝ} (hq0 : 0 ≤ q) (hq1 : q ≤ 1)
    (h1 : |w1 - q * w0| ≤ ε) (h2 : |w2 - q * w1| ≤ ε) : |w2 - q ^ 2 * w0| ≤ 2 * ε := by
  have h3 : |q * (w1 - q * w0)| ≤ ε := by
    rw [abs_mul, abs_of_nonneg hq0]
    calc q * |w1 - q * w0| ≤ 1 * |w1 - q * w0| :=
          mul_le_mul_of_nonneg_right hq1 (abs_nonneg _)
      _ ≤ ε := by linarith
  have e : w2 - q ^ 2 * w0 = (w2 - q * w1) + q * (w1 - q * w0) := by ring
  rw [e]
  calc _ ≤ |w2 - q * w1| + |q * (w1 - q * w0)| := abs_add_le _ _
    _ ≤ ε + ε := add_le_add h2 h3
    _ = 2 * ε := by ring

namespace Frame

variable {m : ℕ} (F : Frame m)

/-- **The split.** -/
theorem split (E : Finset (Cell m)) (u : Cell m → ℝ) (hu : ∀ e ∈ E, |u e| ≤ 1)
    {p ε : ℝ} (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (hε : 0 ≤ ε) (hε4 : 16 * (m : ℝ) ^ 3 ≤ ε ^ 4) :
    ∃ M R : Finset (Cell m), M ⊆ E ∧ R ⊆ E ∧ (∀ e ∈ M, ∀ f ∈ R, ¬ F.Clash e f) ∧
      (∀ i, |∑ e ∈ M.filter (fun e => e.1 = i), u e -
          (1 - p) ^ 2 * ∑ e ∈ E.filter (fun e => e.1 = i), u e| ≤ 2 * ε) ∧
      (∀ j, |∑ e ∈ M.filter (fun e => e.2 = j), u e -
          (1 - p) ^ 2 * ∑ e ∈ E.filter (fun e => e.2 = j), u e| ≤ 2 * ε) ∧
      (∀ i, |((R.filter (fun e => e.1 = i)).card : ℝ) -
          p ^ 2 * (E.filter (fun e => e.1 = i)).card| ≤ 2 * ε) ∧
      (∀ j, |((R.filter (fun e => e.2 = j)).card : ℝ) -
          p ^ 2 * (E.filter (fun e => e.2 = j)).card| ≤ 2 * ε) ∧
      (∀ S U : Finset (Fin m), |((R.filter (fun e => e.1 ∈ S ∧ e.2 ∈ U)).card : ℝ) -
          p ^ 2 * (E.filter (fun e => e.1 ∈ S ∧ e.2 ∈ U)).card| ≤ 2 * (ε * m)) := by
  classical
  have hq0 : 0 ≤ 1 - p := by linarith
  have hq1 : 1 - p ≤ 1 := by linarith
  obtain ⟨X, a1, a2, a3, a4, a5⟩ := F.sumLabels.phase hp0 hp1 E E u hu
  set M1 := E.filter (fun e => X (F.sumLabels.lab e) = false) with hM1
  set R1 := E.filter (fun e => X (F.sumLabels.lab e) = true) with hR1
  have hu1 : ∀ e ∈ M1, |u e| ≤ 1 := fun e he => hu e (mem_filter.1 he).1
  obtain ⟨Y, b1, b2, b3, b4, b5⟩ := F.difLabels.phase hp0 hp1 M1 R1 u hu1
  set M := M1.filter (fun e => Y (F.difLabels.lab e) = false) with hM
  set R := R1.filter (fun e => Y (F.difLabels.lab e) = true) with hR
  have hS4 : ∀ S U : Finset (Fin m),
      16 * (m : ℝ) ^ 3 * (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 ≤ (ε * m) ^ 4 := by
    intro S U
    have hS : (S.card : ℝ) ≤ m := by
      have := card_le_univ S; rw [Fintype.card_fin] at this; exact_mod_cast this
    have hU : (U.card : ℝ) ≤ m := by
      have := card_le_univ U; rw [Fintype.card_fin] at this; exact_mod_cast this
    have hS0 : (0 : ℝ) ≤ S.card := Nat.cast_nonneg _
    have hU0 : (0 : ℝ) ≤ U.card := Nat.cast_nonneg _
    have hm0 : (0 : ℝ) ≤ m := Nat.cast_nonneg _
    have h1 : (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 ≤ (m : ℝ) ^ 2 * (m : ℝ) ^ 2 := by
      gcongr
    calc 16 * (m : ℝ) ^ 3 * (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2
        = 16 * (m : ℝ) ^ 3 * ((S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2) := by ring
      _ ≤ 16 * (m : ℝ) ^ 3 * ((m : ℝ) ^ 2 * (m : ℝ) ^ 2) := by gcongr
      _ = 16 * (m : ℝ) ^ 3 * (m : ℝ) ^ 4 := by ring
      _ ≤ ε ^ 4 * (m : ℝ) ^ 4 := by gcongr
      _ = (ε * m) ^ 4 := by ring
  have hεm : 0 ≤ ε * m := mul_nonneg hε (Nat.cast_nonneg _)
  refine ⟨M, R, (filter_subset _ _).trans (filter_subset _ _),
    (filter_subset _ _).trans (filter_subset _ _), ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro e he f hf hcl
    obtain ⟨he1, heY⟩ := mem_filter.1 he
    obtain ⟨_, heX⟩ := mem_filter.1 he1
    obtain ⟨hf1, hfY⟩ := mem_filter.1 hf
    obtain ⟨_, hfX⟩ := mem_filter.1 hf1
    rcases hcl with h | h
    · have : F.sumLabels.lab e = F.sumLabels.lab f := Subtype.ext h
      rw [this, hfX] at heX
      exact Bool.noConfusion heX
    · have : F.difLabels.lab e = F.difLabels.lab f := Subtype.ext h
      rw [this, hfY] at heY
      exact Bool.noConfusion heY
  · intro i
    have h1 := abs_le_of_pow4 (a1 i) hε4 hε
    have h2 := abs_le_of_pow4 (b1 i) hε4 hε
    rw [abs_sub_comm] at h1 h2
    exact two_step hq0 hq1 h1 h2
  · intro j
    have h1 := abs_le_of_pow4 (a2 j) hε4 hε
    have h2 := abs_le_of_pow4 (b2 j) hε4 hε
    rw [abs_sub_comm] at h1 h2
    exact two_step hq0 hq1 h1 h2
  · intro i
    exact two_step hp0 hp1 (abs_le_of_pow4 (a3 i) hε4 hε) (abs_le_of_pow4 (b3 i) hε4 hε)
  · intro j
    exact two_step hp0 hp1 (abs_le_of_pow4 (a4 j) hε4 hε) (abs_le_of_pow4 (b4 j) hε4 hε)
  · intro S U
    exact two_step hp0 hp1 (abs_le_of_pow4 (a5 S U) (hS4 S U) hεm)
      (abs_le_of_pow4 (b5 S U) (hS4 S U) hεm)

end Frame

end Queens.Rounding
