import Queens.Bounds.Rounding.Frame
import Queens.Bounds.Rounding.Expect
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Data.Fin.VecNotation
import Mathlib.Tactic.FinCases
import Mathlib.Algebra.BigOperators.Fin

/-!
# Splitting the diagonals into main and reserve (one phase)

One family of diagonal labels at a time (sums, then differences). Each label
gets a bit; main cells keep bit `0`, reserve cells bit `1`. We show that some
assignment keeps every row and column of both sets, and every reserve
rectangle, within the stated fourth-power error of its average. The proof
averages a nonnegative potential over all assignments (`Ex`) and takes an
assignment no worse than the average.
-/

namespace Queens.Rounding

open Finset

/-- Four-tuples in which every entry occurs at least twice. -/
def Paired {α : Type*} (x : Fin 4 → α) : Prop := ∀ t, ∃ t', t' ≠ t ∧ x t' = x t

instance {α : Type*} [DecidableEq α] (x : Fin 4 → α) : Decidable (Paired x) := by
  unfold Paired; infer_instance

theorem paired_cases {α : Type*} {x : Fin 4 → α} (hP : Paired x) :
    (x 1 = x 0 ∧ x 3 = x 2) ∨ (x 2 = x 0 ∧ x 3 = x 1) ∨ (x 3 = x 0 ∧ x 2 = x 1) := by
  obtain ⟨t0, h0, e0⟩ := hP 0
  obtain ⟨t1, h1, e1⟩ := hP 1
  obtain ⟨t2, h2, e2⟩ := hP 2
  obtain ⟨t3, h3, e3⟩ := hP 3
  fin_cases t0 <;> fin_cases t1 <;> fin_cases t2 <;> fin_cases t3 <;>
    simp at h0 h1 h2 h3 e0 e1 e2 e3 <;> grind

/-- At most `3 n²` paired four-tuples from a set of size `n`. -/
theorem card_paired_le {α : Type*} [DecidableEq α] (s : Finset α) :
    ((Fintype.piFinset fun _ : Fin 4 => s).filter (fun x => Paired x)).card ≤
      3 * s.card ^ 2 := by
  classical
  let A1 := (s ×ˢ s).image (fun q : α × α => (![q.1, q.1, q.2, q.2] : Fin 4 → α))
  let A2 := (s ×ˢ s).image (fun q : α × α => (![q.1, q.2, q.1, q.2] : Fin 4 → α))
  let A3 := (s ×ˢ s).image (fun q : α × α => (![q.1, q.2, q.2, q.1] : Fin 4 → α))
  have hsub : (Fintype.piFinset fun _ : Fin 4 => s).filter (fun x => Paired x) ⊆
      A1 ∪ A2 ∪ A3 := by
    intro x hx
    obtain ⟨hxs, hP⟩ := mem_filter.1 hx
    rw [Fintype.mem_piFinset] at hxs
    have e : ∀ a b c d, x 0 = a → x 1 = b → x 2 = c → x 3 = d → x = ![a, b, c, d] := by
      intro a b c d ha hb hc hd
      funext i; fin_cases i <;> simp [ha, hb, hc, hd]
    have m1 : ∀ a b, x = ![a, a, b, b] → a ∈ s → b ∈ s → x ∈ A1 ∪ A2 ∪ A3 :=
      fun a b h ha hb => mem_union_left _ (mem_union_left _
        (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, h.symm⟩))
    have m2 : ∀ a b, x = ![a, b, a, b] → a ∈ s → b ∈ s → x ∈ A1 ∪ A2 ∪ A3 :=
      fun a b h ha hb => mem_union_left _ (mem_union_right _
        (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, h.symm⟩))
    have m3 : ∀ a b, x = ![a, b, b, a] → a ∈ s → b ∈ s → x ∈ A1 ∪ A2 ∪ A3 :=
      fun a b h ha hb => mem_union_right _
        (mem_image.2 ⟨(a, b), mem_product.2 ⟨ha, hb⟩, h.symm⟩)
    rcases paired_cases hP with ⟨a, b⟩ | ⟨a, b⟩ | ⟨a, b⟩
    · exact m1 (x 0) (x 2) (e _ _ _ _ rfl a rfl b) (hxs 0) (hxs 2)
    · exact m2 (x 0) (x 1) (e _ _ _ _ rfl rfl a b) (hxs 0) (hxs 1)
    · exact m3 (x 0) (x 1) (e _ _ _ _ rfl rfl b a) (hxs 0) (hxs 1)
  calc _ ≤ (A1 ∪ A2 ∪ A3).card := card_le_card hsub
    _ ≤ A1.card + A2.card + A3.card :=
        (card_union_le _ _).trans (Nat.add_le_add_right (card_union_le _ _) _)
    _ ≤ (s ×ˢ s).card + (s ×ˢ s).card + (s ×ˢ s).card := by
        gcongr <;> exact card_image_le
    _ = 3 * s.card ^ 2 := by rw [card_product]; ring

variable {m : ℕ} {ι : Type*} [Fintype ι] [DecidableEq ι]

/-- The four corners of a rectangle, in the order of the trace expansion. -/
def corner (i i' j j' : Fin m) : Fin 4 → Cell m := ![(i, j), (i', j), (i, j'), (i', j')]

/-- One family of diagonal labels: injective along rows and columns, and in a
genuine rectangle some corner has a label no other corner has. -/
structure Labels (m : ℕ) (ι : Type*) where
  lab : Cell m → ι
  row_inj : ∀ e f : Cell m, e.1 = f.1 → lab e = lab f → e = f
  col_inj : ∀ e f : Cell m, e.2 = f.2 → lab e = lab f → e = f
  rect : ∀ i i' j j' : Fin m, i ≠ i' → j ≠ j' →
    ∃ t0 : Fin 4, ∀ t, t ≠ t0 → lab (corner i i' j j' t) ≠ lab (corner i i' j j' t0)

namespace Labels

variable (L : Labels m ι)

/-- Centred bit of a cell's label. -/
def y (p : ℝ) (X : ι → Bool) (e : Cell m) : ℝ := cen p (X (L.lab e))

/-- With independent bits of mean `0 ≤ p ≤ 1`, the centred weighted sum has fourth
moment at most `3 |s|²` when labels on `s` are distinct and each weight has
absolute value at most one. -/
theorem Ex_pow4_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (s : Finset (Cell m))
    (hs : ∀ e ∈ s, ∀ f ∈ s, L.lab e = L.lab f → e = f)
    (u : Cell m → ℝ) (hu : ∀ e ∈ s, |u e| ≤ 1) :
    Ex p (fun X => (∑ e ∈ s, u e * L.y p X e) ^ 4) ≤ 3 * (s.card : ℝ) ^ 2 := by
  classical
  simp only [sum_pow', prod_mul_distrib]
  rw [Ex_sum]
  simp only [Ex_mul_const]
  have hterm : ∀ x ∈ Fintype.piFinset (fun _ : Fin 4 => s),
      (∏ t, u (x t)) * Ex p (fun X => ∏ t, L.y p X (x t)) ≤
        if Paired x then 1 else 0 := by
    intro x hx
    rw [Fintype.mem_piFinset] at hx
    have hu' : |∏ t, u (x t)| ≤ 1 := by
      rw [abs_prod]
      exact prod_le_one₀ (fun _ _ => abs_nonneg _) (fun t _ => hu _ (hx t))
    split_ifs with hP
    · have hE := abs_Ex_monomial_le h0 h1 (fun t => L.lab (x t))
      calc _ ≤ |(∏ t, u (x t)) * Ex p (fun X => ∏ t, L.y p X (x t))| := le_abs_self _
        _ = |∏ t, u (x t)| * |Ex p (fun X => ∏ t, cen p (X (L.lab (x t))))| := by
            rw [abs_mul]; rfl
        _ ≤ 1 * 1 := mul_le_mul hu' hE (abs_nonneg _) zero_le_one
        _ = 1 := one_mul 1
    · unfold Paired at hP
      push Not at hP
      obtain ⟨t0, ht0⟩ := hP
      have hz : Ex p (fun X => ∏ t, cen p (X (L.lab (x t)))) = 0 := by
        apply Ex_monomial_eq_zero p (fun t => L.lab (x t)) (t0 := t0)
        intro t ht hlab
        exact ht0 t ht (hs _ (hx t) _ (hx t0) hlab)
      have : Ex p (fun X => ∏ t, L.y p X (x t)) = 0 := hz
      rw [this, mul_zero]
  calc _ ≤ ∑ x ∈ Fintype.piFinset (fun _ : Fin 4 => s), (if Paired x then (1 : ℝ) else 0) :=
        sum_le_sum hterm
    _ = (((Fintype.piFinset fun _ : Fin 4 => s).filter (fun x => Paired x)).card : ℝ) := by
        rw [sum_boole]
    _ ≤ 3 * (s.card : ℝ) ^ 2 := by exact_mod_cast card_paired_le s

/-- Reserve matrix: the centred bit on reserve cells, zero elsewhere. -/
def Z (R : Finset (Cell m)) (p : ℝ) (X : ι → Bool) (i j : Fin m) : ℝ :=
  (if (i, j) ∈ R then (1 : ℝ) else 0) * L.y p X (i, j)

/-- The trace term `tr((Z Zᵀ)²)`, written as a sum of squares of row products. -/
def tr (R : Finset (Cell m)) (p : ℝ) (X : ι → Bool) : ℝ :=
  ∑ i, ∑ i', (∑ j, L.Z R p X i j * L.Z R p X i' j) ^ 2

omit [Fintype ι] [DecidableEq ι] in
theorem tr_nonneg (R : Finset (Cell m)) (p : ℝ) (X : ι → Bool) : 0 ≤ L.tr R p X :=
  sum_nonneg (fun _ _ => sum_nonneg (fun _ _ => sq_nonneg _))

/-- Genuine rectangles average to zero, so the trace averages at most `2 m³`. -/
theorem Ex_tr_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (R : Finset (Cell m)) :
    Ex p (L.tr R p) ≤ 2 * (m : ℝ) ^ 3 := by
  classical
  set ind : Fin m → Fin m → ℝ := fun i j => if (i, j) ∈ R then (1 : ℝ) else 0 with hind
  have ind01 : ∀ i j, 0 ≤ ind i j ∧ ind i j ≤ 1 := by
    intro i j; simp only [hind]; split_ifs <;> norm_num
  have hexp : ∀ X, L.tr R p X = ∑ i, ∑ i', ∑ j, ∑ j',
      (ind i j * ind i' j * ind i j' * ind i' j') *
        ∏ t, L.y p X (corner i i' j j' t) := by
    intro X
    unfold tr
    refine sum_congr rfl (fun i _ => sum_congr rfl (fun i' _ => ?_))
    rw [sq, sum_mul_sum]
    refine sum_congr rfl (fun j _ => sum_congr rfl (fun j' _ => ?_))
    have hc : ∏ t, L.y p X (corner i i' j j' t) =
        L.y p X (i, j) * L.y p X (i', j) * L.y p X (i, j') * L.y p X (i', j') := by
      rw [Fin.prod_univ_four]; rfl
    rw [hc]
    simp only [Z, hind]
    ring
  have hE : Ex p (L.tr R p) = ∑ i, ∑ i', ∑ j, ∑ j',
      (ind i j * ind i' j * ind i j' * ind i' j') *
        Ex p (fun X => ∏ t, L.y p X (corner i i' j j' t)) := by
    rw [show L.tr R p = fun X => L.tr R p X from rfl]
    simp only [hexp, Ex_sum, Ex_mul_const]
  have hterm : ∀ i i' j j' : Fin m,
      (ind i j * ind i' j * ind i j' * ind i' j') *
        Ex p (fun X => ∏ t, L.y p X (corner i i' j j' t)) ≤
          (if i = i' then (1 : ℝ) else 0) + (if j = j' then (1 : ℝ) else 0) := by
    intro i i' j j'
    have hc0 : 0 ≤ ind i j * ind i' j * ind i j' * ind i' j' := by
      have := ind01 i j; have := ind01 i' j; have := ind01 i j'; have := ind01 i' j'
      positivity
    have hc1 : ind i j * ind i' j * ind i j' * ind i' j' ≤ 1 := by
      have productBound {a b : ℝ} (ha : a ≤ 1) (hb : 0 ≤ b) (hb1 : b ≤ 1) : a * b ≤ 1 := by
        calc
          a * b ≤ 1 * b := mul_le_mul_of_nonneg_right ha hb
          _ = b := one_mul b
          _ ≤ 1 := hb1
      obtain ⟨_, a1⟩ := ind01 i j; obtain ⟨b0, b1⟩ := ind01 i' j
      obtain ⟨c0, c1⟩ := ind01 i j'; obtain ⟨d0, d1⟩ := ind01 i' j'
      have h1 : ind i j * ind i' j ≤ 1 := productBound a1 b0 b1
      have h2 : ind i j * ind i' j * ind i j' ≤ 1 := productBound h1 c0 c1
      exact productBound h2 d0 d1
    by_cases hii : i = i'
    · have hE1 := abs_Ex_monomial_le h0 h1 (fun t => L.lab (corner i i' j j' t))
      have : (ind i j * ind i' j * ind i j' * ind i' j') *
          Ex p (fun X => ∏ t, L.y p X (corner i i' j j' t)) ≤ 1 := by
        calc _ ≤ |(ind i j * ind i' j * ind i j' * ind i' j') *
              Ex p (fun X => ∏ t, L.y p X (corner i i' j j' t))| := le_abs_self _
          _ = |ind i j * ind i' j * ind i j' * ind i' j'| *
              |Ex p (fun X => ∏ t, cen p (X (L.lab (corner i i' j j' t))))| := by
              rw [abs_mul]; rfl
          _ ≤ 1 * 1 := by
              rw [abs_of_nonneg hc0]; exact mul_le_mul hc1 hE1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [ite_eq_left hii]
      split_ifs <;> linarith
    by_cases hjj : j = j'
    · have hE1 := abs_Ex_monomial_le h0 h1 (fun t => L.lab (corner i i' j j' t))
      have : (ind i j * ind i' j * ind i j' * ind i' j') *
          Ex p (fun X => ∏ t, L.y p X (corner i i' j j' t)) ≤ 1 := by
        calc _ ≤ |(ind i j * ind i' j * ind i j' * ind i' j') *
              Ex p (fun X => ∏ t, L.y p X (corner i i' j j' t))| := le_abs_self _
          _ = |ind i j * ind i' j * ind i j' * ind i' j'| *
              |Ex p (fun X => ∏ t, cen p (X (L.lab (corner i i' j j' t))))| := by
              rw [abs_mul]; rfl
          _ ≤ 1 * 1 := by
              rw [abs_of_nonneg hc0]; exact mul_le_mul hc1 hE1 (abs_nonneg _) zero_le_one
          _ = 1 := one_mul 1
      rw [ite_eq_right hii, ite_eq_left hjj, zero_add]
      exact this
    · obtain ⟨t0, ht0⟩ := L.rect i i' j j' hii hjj
      have hz : Ex p (fun X => ∏ t, cen p (X (L.lab (corner i i' j j' t)))) = 0 :=
        Ex_monomial_eq_zero p _ (t0 := t0) ht0
      have : Ex p (fun X => ∏ t, L.y p X (corner i i' j j' t)) = 0 := hz
      rw [this, mul_zero, ite_eq_right hii, ite_eq_right hjj]; norm_num
  rw [hE]
  calc _ ≤ ∑ i : Fin m, ∑ i' : Fin m, ∑ j : Fin m, ∑ j' : Fin m,
        ((if i = i' then (1 : ℝ) else 0) + (if j = j' then (1 : ℝ) else 0)) :=
        sum_le_sum (fun i _ => sum_le_sum (fun i' _ => sum_le_sum (fun j _ =>
          sum_le_sum (fun j' _ => hterm i i' j j'))))
    _ = 2 * (m : ℝ) ^ 3 := by
        simp only [sum_add_distrib, sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul,
          sum_ite_eq, mem_univ, ite_true]
        simp
        ring

omit [Fintype ι] [DecidableEq ι] in
/-- A reserve rectangle's centred count is controlled by the trace. -/
theorem rect_pow4_le (R : Finset (Cell m)) (p : ℝ) (X : ι → Bool) (S U : Finset (Fin m)) :
    (∑ i ∈ S, ∑ j ∈ U, L.Z R p X i j) ^ 4 ≤
      (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * L.tr R p X := by
  set G : Fin m → Fin m → ℝ := fun i i' => ∑ j, L.Z R p X i j * L.Z R p X i' j with hG
  have step1 : (∑ i ∈ S, ∑ j ∈ U, L.Z R p X i j) ^ 2 ≤
      (U.card : ℝ) * ∑ i ∈ S, ∑ i' ∈ S, G i i' := by
    rw [sum_comm]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    gcongr
    calc ∑ j ∈ U, (∑ i ∈ S, L.Z R p X i j) ^ 2
        ≤ ∑ j, (∑ i ∈ S, L.Z R p X i j) ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = ∑ i ∈ S, ∑ i' ∈ S, G i i' := by
          simp only [hG, sq, sum_mul_sum]
          rw [sum_comm]
          refine sum_congr rfl (fun i _ => ?_)
          rw [sum_comm]
  have step2 : (∑ i ∈ S, ∑ i' ∈ S, G i i') ^ 2 ≤ (S.card : ℝ) ^ 2 * L.tr R p X := by
    rw [← sum_product' (f := fun i i' => G i i')]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [card_product, Nat.cast_mul, ← sq]
    gcongr
    calc ∑ q ∈ S ×ˢ S, G q.1 q.2 ^ 2 ≤ ∑ q : Fin m × Fin m, G q.1 q.2 ^ 2 :=
          sum_le_sum_of_subset_of_nonneg (subset_univ _) (fun _ _ _ => sq_nonneg _)
      _ = L.tr R p X := by
          rw [Fintype.sum_prod_type]; rfl
  have hA := sq_nonneg (∑ i ∈ S, ∑ j ∈ U, L.Z R p X i j)
  calc (∑ i ∈ S, ∑ j ∈ U, L.Z R p X i j) ^ 4
      = ((∑ i ∈ S, ∑ j ∈ U, L.Z R p X i j) ^ 2) ^ 2 := by ring
    _ ≤ ((U.card : ℝ) * ∑ i ∈ S, ∑ i' ∈ S, G i i') ^ 2 := pow_le_pow_left₀ hA step1 2
    _ = (U.card : ℝ) ^ 2 * (∑ i ∈ S, ∑ i' ∈ S, G i i') ^ 2 := by ring
    _ ≤ (U.card : ℝ) ^ 2 * ((S.card : ℝ) ^ 2 * L.tr R p X) := by gcongr
    _ = _ := by ring

theorem card_row_le (s : Finset (Cell m)) (i : Fin m) :
    (s.filter (fun e => e.1 = i)).card ≤ m := by
  calc (s.filter (fun e => e.1 = i)).card ≤ (univ : Finset (Fin m)).card := by
        refine card_le_card_of_injOn (fun e : Cell m => e.2) (fun _ _ => mem_univ _) ?_
        intro e he f hf h
        have h1 : e.1 = i := (mem_filter.1 (mem_coe.1 he)).2
        have h2 : f.1 = i := (mem_filter.1 (mem_coe.1 hf)).2
        exact Prod.ext (h1.trans h2.symm) h
    _ = m := by simp

theorem card_col_le (s : Finset (Cell m)) (j : Fin m) :
    (s.filter (fun e => e.2 = j)).card ≤ m := by
  calc (s.filter (fun e => e.2 = j)).card ≤ (univ : Finset (Fin m)).card := by
        refine card_le_card_of_injOn (fun e : Cell m => e.1) (fun _ _ => mem_univ _) ?_
        intro e he f hf h
        have h1 : e.2 = j := (mem_filter.1 (mem_coe.1 he)).2
        have h2 : f.2 = j := (mem_filter.1 (mem_coe.1 hf)).2
        exact Prod.ext h (h1.trans h2.symm)
    _ = m := by simp

/-- The potential: fourth powers of main and reserve line errors, and the trace. -/
def Pot (M R : Finset (Cell m)) (u : Cell m → ℝ) (p : ℝ) (X : ι → Bool) : ℝ :=
  ∑ i, ((∑ e ∈ M.filter (fun e => e.1 = i), u e * L.y p X e) ^ 4 +
        (∑ e ∈ R.filter (fun e => e.1 = i), 1 * L.y p X e) ^ 4) +
  ∑ j, ((∑ e ∈ M.filter (fun e => e.2 = j), u e * L.y p X e) ^ 4 +
        (∑ e ∈ R.filter (fun e => e.2 = j), 1 * L.y p X e) ^ 4) +
  L.tr R p X

theorem Ex_Pot_le {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (M R : Finset (Cell m))
    (u : Cell m → ℝ) (hu : ∀ e ∈ M, |u e| ≤ 1) :
    Ex p (L.Pot M R u p) ≤ 14 * (m : ℝ) ^ 3 := by
  have hr : ∀ (s : Finset (Cell m)) (i : Fin m),
      ∀ e ∈ s.filter (fun e => e.1 = i), ∀ f ∈ s.filter (fun e => e.1 = i),
        L.lab e = L.lab f → e = f := fun s i e he f hf h =>
    L.row_inj e f ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) h
  have hc : ∀ (s : Finset (Cell m)) (j : Fin m),
      ∀ e ∈ s.filter (fun e => e.2 = j), ∀ f ∈ s.filter (fun e => e.2 = j),
        L.lab e = L.lab f → e = f := fun s j e he f hf h =>
    L.col_inj e f ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) h
  have hM : ∀ (P : Cell m → Prop) [DecidablePred P], ∀ e ∈ M.filter P, |u e| ≤ 1 :=
    fun P _ e he => hu e (mem_filter.1 he).1
  have h1' : ∀ (s : Finset (Cell m)) (P : Cell m → Prop) [DecidablePred P],
      ∀ e ∈ s.filter P, |(fun _ : Cell m => (1 : ℝ)) e| ≤ 1 := fun _ _ _ _ _ => by simp
  have hm2 : ∀ (k : ℕ), k ≤ m → 3 * (k : ℝ) ^ 2 ≤ 3 * (m : ℝ) ^ 2 := by
    intro k hk
    have : (k : ℝ) ≤ m := by exact_mod_cast hk
    have : 0 ≤ (k : ℝ) := Nat.cast_nonneg _
    nlinarith
  unfold Pot
  rw [Ex_add, Ex_add, Ex_sum, Ex_sum]
  simp only [Ex_add]
  have bound_rows : ∑ i : Fin m,
      (Ex p (fun X => (∑ e ∈ M.filter (fun e => e.1 = i), u e * L.y p X e) ^ 4) +
       Ex p (fun X => (∑ e ∈ R.filter (fun e => e.1 = i), 1 * L.y p X e) ^ 4)) ≤
        ∑ _i : Fin m, (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) ^ 2) := by
    apply sum_le_sum
    intro i _
    gcongr
    · exact (L.Ex_pow4_le h0 h1 _ (hr M i) u (hM _)).trans (hm2 _ (card_row_le M i))
    · exact (L.Ex_pow4_le h0 h1 _ (hr R i) _ (h1' R _)).trans (hm2 _ (card_row_le R i))
  have bound_cols : ∑ j : Fin m,
      (Ex p (fun X => (∑ e ∈ M.filter (fun e => e.2 = j), u e * L.y p X e) ^ 4) +
       Ex p (fun X => (∑ e ∈ R.filter (fun e => e.2 = j), 1 * L.y p X e) ^ 4)) ≤
        ∑ _j : Fin m, (3 * (m : ℝ) ^ 2 + 3 * (m : ℝ) ^ 2) := by
    apply sum_le_sum
    intro j _
    gcongr
    · exact (L.Ex_pow4_le h0 h1 _ (hc M j) u (hM _)).trans (hm2 _ (card_col_le M j))
    · exact (L.Ex_pow4_le h0 h1 _ (hc R j) _ (h1' R _)).trans (hm2 _ (card_col_le R j))
  have htr := L.Ex_tr_le h0 h1 R
  simp only [sum_const, card_univ, Fintype.card_fin, nsmul_eq_mul] at bound_rows bound_cols
  have : Ex p (L.tr R p) = Ex p (fun X => L.tr R p X) := rfl
  rw [← this]
  nlinarith [bound_rows, bound_cols, htr]

omit [Fintype ι] [DecidableEq ι] in
/-- Centred count of a set: hits minus `p` times its size. -/
theorem sum_y (p : ℝ) (X : ι → Bool) (s : Finset (Cell m)) :
    ∑ e ∈ s, L.y p X e =
      ((s.filter (fun e => X (L.lab e) = true)).card : ℝ) - p * s.card := by
  simp only [y, cen, sum_sub_distrib, sum_const, nsmul_eq_mul]
  rw [sum_ite, sum_const_zero, add_zero, sum_const, nsmul_eq_mul, mul_one, mul_comm]

omit [Fintype ι] [DecidableEq ι] in
/-- The weighted centred sum equals `(1 - p)` times the total weight minus the
weight retained in the main part. -/
theorem sum_uy (p : ℝ) (X : ι → Bool) (s : Finset (Cell m)) (u : Cell m → ℝ) :
    ∑ e ∈ s, u e * L.y p X e =
      (1 - p) * ∑ e ∈ s, u e - ∑ e ∈ s.filter (fun e => X (L.lab e) = false), u e := by
  have hsplit := sum_filter_add_sum_filter_not s (fun e => X (L.lab e) = false) u
  rw [← sum_filter_add_sum_filter_not s (fun e => X (L.lab e) = false)
    (fun e => u e * L.y p X e)]
  have hF : ∑ e ∈ s.filter (fun e => X (L.lab e) = false), u e * L.y p X e =
      -p * ∑ e ∈ s.filter (fun e => X (L.lab e) = false), u e := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    have := (mem_filter.1 he).2
    simp [y, cen, this]
    ring
  have hT : ∑ e ∈ s.filter (fun e => ¬ X (L.lab e) = false), u e * L.y p X e =
      (1 - p) * ∑ e ∈ s.filter (fun e => ¬ X (L.lab e) = false), u e := by
    rw [mul_sum]
    apply sum_congr rfl
    intro e he
    have := (mem_filter.1 he).2
    simp only [Bool.not_eq_false] at this
    simp [y, cen, this]
    ring
  rw [hF, hT, ← hsplit]
  ring

/-- **One phase of the split.** Some assignment of bits keeps all main and
reserve line errors, and all reserve rectangle errors, within fourth-power bounds. -/
theorem phase {p : ℝ} (h0 : 0 ≤ p) (h1 : p ≤ 1) (M R : Finset (Cell m))
    (u : Cell m → ℝ) (hu : ∀ e ∈ M, |u e| ≤ 1) :
    ∃ X : ι → Bool,
      (∀ i, ((1 - p) * ∑ e ∈ M.filter (fun e => e.1 = i), u e -
          ∑ e ∈ (M.filter (fun e => X (L.lab e) = false)).filter (fun e => e.1 = i), u e) ^ 4
            ≤ 16 * (m : ℝ) ^ 3) ∧
      (∀ j, ((1 - p) * ∑ e ∈ M.filter (fun e => e.2 = j), u e -
          ∑ e ∈ (M.filter (fun e => X (L.lab e) = false)).filter (fun e => e.2 = j), u e) ^ 4
            ≤ 16 * (m : ℝ) ^ 3) ∧
      (∀ i, ((((R.filter (fun e => X (L.lab e) = true)).filter (fun e => e.1 = i)).card : ℝ) -
          p * (R.filter (fun e => e.1 = i)).card) ^ 4 ≤ 16 * (m : ℝ) ^ 3) ∧
      (∀ j, ((((R.filter (fun e => X (L.lab e) = true)).filter (fun e => e.2 = j)).card : ℝ) -
          p * (R.filter (fun e => e.2 = j)).card) ^ 4 ≤ 16 * (m : ℝ) ^ 3) ∧
      (∀ S U : Finset (Fin m),
        ((((R.filter (fun e => X (L.lab e) = true)).filter
            (fun e => e.1 ∈ S ∧ e.2 ∈ U)).card : ℝ) -
          p * (R.filter (fun e => e.1 ∈ S ∧ e.2 ∈ U)).card) ^ 4 ≤
            16 * (m : ℝ) ^ 3 * (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2) := by
  obtain ⟨X, hX⟩ := exists_le_Ex h0 h1 (L.Pot M R u p)
  have hP := hX.trans (L.Ex_Pot_le h0 h1 M R u hu)
  have hm : (14 : ℝ) * (m : ℝ) ^ 3 ≤ 16 * (m : ℝ) ^ 3 := by
    have : (0 : ℝ) ≤ (m : ℝ) ^ 3 := by positivity
    linarith
  have hP' : L.Pot M R u p X ≤ 16 * (m : ℝ) ^ 3 := hP.trans hm
  -- pieces of the potential
  set A : Fin m → ℝ := fun i => (∑ e ∈ M.filter (fun e => e.1 = i), u e * L.y p X e) ^ 4
  set B : Fin m → ℝ := fun i => (∑ e ∈ R.filter (fun e => e.1 = i), 1 * L.y p X e) ^ 4
  set C : Fin m → ℝ := fun j => (∑ e ∈ M.filter (fun e => e.2 = j), u e * L.y p X e) ^ 4
  set D : Fin m → ℝ := fun j => (∑ e ∈ R.filter (fun e => e.2 = j), 1 * L.y p X e) ^ 4
  have hA0 : ∀ i, 0 ≤ A i := fun i => by positivity
  have hB0 : ∀ i, 0 ≤ B i := fun i => by positivity
  have hC0 : ∀ j, 0 ≤ C j := fun j => by positivity
  have hD0 : ∀ j, 0 ≤ D j := fun j => by positivity
  have hpot : L.Pot M R u p X = ∑ i, (A i + B i) + ∑ j, (C j + D j) + L.tr R p X := rfl
  have hT0 := L.tr_nonneg R p X
  have hS1 : ∀ i, A i + B i ≤ ∑ i, (A i + B i) := fun i =>
    single_le_sum (f := fun i => A i + B i) (fun i _ => add_nonneg (hA0 i) (hB0 i)) (mem_univ i)
  have hS2 : ∀ j, C j + D j ≤ ∑ j, (C j + D j) := fun j =>
    single_le_sum (f := fun j => C j + D j) (fun j _ => add_nonneg (hC0 j) (hD0 j)) (mem_univ j)
  have hS1n : 0 ≤ ∑ i, (A i + B i) := sum_nonneg (fun i _ => add_nonneg (hA0 i) (hB0 i))
  have hS2n : 0 ≤ ∑ j, (C j + D j) := sum_nonneg (fun j _ => add_nonneg (hC0 j) (hD0 j))
  rw [hpot] at hP'
  refine ⟨X, ?_, ?_, ?_, ?_, ?_⟩
  · intro i
    have e1 := L.sum_uy p X (M.filter (fun e => e.1 = i)) u
    rw [filter_comm] at e1
    have : A i ≤ 16 * (m : ℝ) ^ 3 := by linarith [hS1 i, hB0 i]
    simp only [A] at this
    rwa [e1] at this
  · intro j
    have e1 := L.sum_uy p X (M.filter (fun e => e.2 = j)) u
    rw [filter_comm] at e1
    have : C j ≤ 16 * (m : ℝ) ^ 3 := by linarith [hS2 j, hD0 j]
    simp only [C] at this
    rwa [e1] at this
  · intro i
    have e1 := L.sum_y p X (R.filter (fun e => e.1 = i))
    rw [filter_comm] at e1
    have : B i ≤ 16 * (m : ℝ) ^ 3 := by linarith [hS1 i, hA0 i]
    simp only [B, one_mul] at this
    rwa [e1] at this
  · intro j
    have e1 := L.sum_y p X (R.filter (fun e => e.2 = j))
    rw [filter_comm] at e1
    have : D j ≤ 16 * (m : ℝ) ^ 3 := by linarith [hS2 j, hC0 j]
    simp only [D, one_mul] at this
    rwa [e1] at this
  · intro S U
    have hrect := L.rect_pow4_le R p X S U
    have hz : ∑ i ∈ S, ∑ j ∈ U, L.Z R p X i j =
        ∑ e ∈ R.filter (fun e => e.1 ∈ S ∧ e.2 ∈ U), L.y p X e := by
      rw [← sum_product' (f := fun i j => L.Z R p X i j)]
      simp only [Z, ite_mul, one_mul, zero_mul]
      rw [← sum_filter]
      apply sum_congr _ (fun _ _ => rfl)
      ext e
      simp only [mem_filter, mem_product]
      tauto
    rw [hz, L.sum_y, filter_comm] at hrect
    have hT : L.tr R p X ≤ 16 * (m : ℝ) ^ 3 := by linarith
    calc _ ≤ (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * L.tr R p X := hrect
      _ ≤ (S.card : ℝ) ^ 2 * (U.card : ℝ) ^ 2 * (16 * (m : ℝ) ^ 3) := by gcongr
      _ = _ := by ring

end Labels

end Queens.Rounding
