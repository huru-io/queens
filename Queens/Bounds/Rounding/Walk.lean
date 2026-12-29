import Queens.Bounds.Rounding.Augment

/-!
# Walks and their degenerate cases

A walk is a triple `(a, b, d)` of cells of `P` with the four new cells
`(x, a.2)`, `(a.1, b.2)`, `(b.1, d.2)`, `(d.1, y)` all in `C`. It is degenerate
when two of `a, b, d` coincide or two new cells share a diagonal.
When `P` is rainbow, each of the fifteen kinds of degeneracy determines one of the
three cells from the other two, giving at most `15 |P|²` degenerate walks.
-/

namespace Queens.Rounding

open Finset

namespace Frame

variable {m : ℕ} (F : Frame m) (x y : Fin m)

abbrev Tri (m : ℕ) := Cell m × Cell m × Cell m

/-- The four new cells of a walk. -/
def n1 (t : Tri m) : Cell m := (x, t.1.2)
def n2 (t : Tri m) : Cell m := (t.1.1, t.2.1.2)
def n3 (t : Tri m) : Cell m := (t.2.1.1, t.2.2.2)
def n4 (t : Tri m) : Cell m := (t.2.2.1, y)

/-- The fifteen degenerate cases. -/
def Bad (t : Tri m) : Prop :=
  t.1 = t.2.1 ∨ t.2.1 = t.2.2 ∨ t.1 = t.2.2 ∨
  F.sm (n1 x t) = F.sm (n2 t) ∨ F.df (n1 x t) = F.df (n2 t) ∨
  F.sm (n1 x t) = F.sm (n3 t) ∨ F.df (n1 x t) = F.df (n3 t) ∨
  F.sm (n1 x t) = F.sm (n4 y t) ∨ F.df (n1 x t) = F.df (n4 y t) ∨
  F.sm (n2 t) = F.sm (n3 t) ∨ F.df (n2 t) = F.df (n3 t) ∨
  F.sm (n2 t) = F.sm (n4 y t) ∨ F.df (n2 t) = F.df (n4 y t) ∨
  F.sm (n3 t) = F.sm (n4 y t) ∨ F.df (n3 t) = F.df (n4 y t)

instance (t : Tri m) : Decidable (F.Bad x y t) := by
  unfold Bad; infer_instance

variable {F}

theorem card_le_sq {P : Finset (Cell m)} {T : Finset (Tri m)}
    (_hT : T ⊆ P ×ˢ P ×ˢ P) (g : Tri m → Cell m × Cell m)
    (hg : ∀ t ∈ T, g t ∈ P ×ˢ P) (hinj : Set.InjOn g T) : T.card ≤ P.card ^ 2 := by
  have := card_le_card_of_injOn g hg hinj
  rwa [card_product, ← pow_two] at this

/-- Degenerate walks are few. -/
theorem card_bad {P : Finset (Cell m)} (hP : F.Rainbow P) (T : Finset (Tri m))
    (hT : T ⊆ P ×ˢ P ×ˢ P) :
    (T.filter (F.Bad x y)).card ≤ 15 * P.card ^ 2 := by
  have memP : ∀ t ∈ T, t.1 ∈ P ∧ t.2.1 ∈ P ∧ t.2.2 ∈ P := by
    intro t ht
    have := hT ht
    simp only [mem_product] at this
    exact this
  -- the three projections
  let g1 : Tri m → Cell m × Cell m := fun t => (t.1, t.2.1)
  let g2 : Tri m → Cell m × Cell m := fun t => (t.1, t.2.2)
  have hg1 : ∀ (p : Tri m → Prop) [DecidablePred p],
      ∀ t ∈ T.filter p, g1 t ∈ P ×ˢ P := by
    intro p _ t ht
    have := memP t (mem_filter.1 ht).1
    exact mem_product.2 ⟨this.1, this.2.1⟩
  have hg2 : ∀ (p : Tri m → Prop) [DecidablePred p],
      ∀ t ∈ T.filter p, g2 t ∈ P ×ˢ P := by
    intro p _ t ht
    have := memP t (mem_filter.1 ht).1
    exact mem_product.2 ⟨this.1, this.2.2⟩
  have sub : ∀ (p : Tri m → Prop) [DecidablePred p], T.filter p ⊆ P ×ˢ P ×ˢ P :=
    fun p _ => (filter_subset _ _).trans hT
  -- third cell determined by the first two through its column or row
  have by_col : ∀ (p : Tri m → Prop) [DecidablePred p],
      (∀ t ∈ T.filter p, ∀ t' ∈ T.filter p, g1 t = g1 t' → F.c t.2.2.2 = F.c t'.2.2.2) →
      (T.filter p).card ≤ P.card ^ 2 := by
    intro p _ h
    refine card_le_sq (sub p) g1 (hg1 p) ?_
    intro t ht t' ht' hg
    have e := F.c_inj (h t ht t' ht' hg)
    have hd := hP.eq_of_col (memP t (mem_filter.1 ht).1).2.2
      (memP t' (mem_filter.1 ht').1).2.2 e
    simp only [g1, Prod.mk.injEq] at hg
    exact Prod.ext hg.1 (Prod.ext hg.2 hd)
  have by_row : ∀ (p : Tri m → Prop) [DecidablePred p],
      (∀ t ∈ T.filter p, ∀ t' ∈ T.filter p, g1 t = g1 t' → F.r t.2.2.1 = F.r t'.2.2.1) →
      (T.filter p).card ≤ P.card ^ 2 := by
    intro p _ h
    refine card_le_sq (sub p) g1 (hg1 p) ?_
    intro t ht t' ht' hg
    have e := F.r_inj (h t ht t' ht' hg)
    have hd := hP.eq_of_row (memP t (mem_filter.1 ht).1).2.2
      (memP t' (mem_filter.1 ht').1).2.2 e
    simp only [g1, Prod.mk.injEq] at hg
    exact Prod.ext hg.1 (Prod.ext hg.2 hd)
  -- middle cell determined by the outer two
  have mid_col : ∀ (p : Tri m → Prop) [DecidablePred p],
      (∀ t ∈ T.filter p, ∀ t' ∈ T.filter p, g2 t = g2 t' → F.c t.2.1.2 = F.c t'.2.1.2) →
      (T.filter p).card ≤ P.card ^ 2 := by
    intro p _ h
    refine card_le_sq (sub p) g2 (hg2 p) ?_
    intro t ht t' ht' hg
    have e := F.c_inj (h t ht t' ht' hg)
    have hd := hP.eq_of_col (memP t (mem_filter.1 ht).1).2.1
      (memP t' (mem_filter.1 ht').1).2.1 e
    simp only [g2, Prod.mk.injEq] at hg
    exact Prod.ext hg.1 (Prod.ext hd hg.2)
  have mid_row : ∀ (p : Tri m → Prop) [DecidablePred p],
      (∀ t ∈ T.filter p, ∀ t' ∈ T.filter p, g2 t = g2 t' → F.r t.2.1.1 = F.r t'.2.1.1) →
      (T.filter p).card ≤ P.card ^ 2 := by
    intro p _ h
    refine card_le_sq (sub p) g2 (hg2 p) ?_
    intro t ht t' ht' hg
    have e := F.r_inj (h t ht t' ht' hg)
    have hd := hP.eq_of_row (memP t (mem_filter.1 ht).1).2.1
      (memP t' (mem_filter.1 ht').1).2.1 e
    simp only [g2, Prod.mk.injEq] at hg
    exact Prod.ext hg.1 (Prod.ext hd hg.2)
  -- split the fifteen cases
  have split : T.filter (F.Bad x y) ⊆
      T.filter (fun t => t.1 = t.2.1) ∪ T.filter (fun t => t.2.1 = t.2.2) ∪
      T.filter (fun t => t.1 = t.2.2) ∪
      T.filter (fun t => F.sm (n1 x t) = F.sm (n2 t)) ∪
      T.filter (fun t => F.df (n1 x t) = F.df (n2 t)) ∪
      T.filter (fun t => F.sm (n1 x t) = F.sm (n3 t)) ∪
      T.filter (fun t => F.df (n1 x t) = F.df (n3 t)) ∪
      T.filter (fun t => F.sm (n1 x t) = F.sm (n4 y t)) ∪
      T.filter (fun t => F.df (n1 x t) = F.df (n4 y t)) ∪
      T.filter (fun t => F.sm (n2 t) = F.sm (n3 t)) ∪
      T.filter (fun t => F.df (n2 t) = F.df (n3 t)) ∪
      T.filter (fun t => F.sm (n2 t) = F.sm (n4 y t)) ∪
      T.filter (fun t => F.df (n2 t) = F.df (n4 y t)) ∪
      T.filter (fun t => F.sm (n3 t) = F.sm (n4 y t)) ∪
      T.filter (fun t => F.df (n3 t) = F.df (n4 y t)) := by
    intro t ht
    simp only [mem_filter, mem_union, Bad] at ht ⊢
    tauto
  -- bound every piece
  have c1 : (T.filter (fun t => t.1 = t.2.1)).card ≤ P.card ^ 2 := by
    apply mid_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g2, Prod.mk.injEq] at hg
    rw [← a, ← a', hg.1]
  have c2 : (T.filter (fun t => t.2.1 = t.2.2)).card ≤ P.card ^ 2 := by
    apply by_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    rw [← a, ← a', hg.2]
  have c3 : (T.filter (fun t => t.1 = t.2.2)).card ≤ P.card ^ 2 := by
    apply by_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    rw [← a, ← a', hg.1]
  have s12 : (T.filter (fun t => F.sm (n1 x t) = F.sm (n2 t))).card ≤ P.card ^ 2 := by
    apply mid_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g2, Prod.mk.injEq] at hg
    simp only [sm, n1, n2] at a a'
    rw [hg.1] at a; linarith
  have d12 : (T.filter (fun t => F.df (n1 x t) = F.df (n2 t))).card ≤ P.card ^ 2 := by
    apply mid_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g2, Prod.mk.injEq] at hg
    simp only [df, n1, n2] at a a'
    rw [hg.1] at a; linarith
  have s13 : (T.filter (fun t => F.sm (n1 x t) = F.sm (n3 t))).card ≤ P.card ^ 2 := by
    apply by_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [sm, n1, n3] at a a'
    rw [hg.1, hg.2] at a; linarith
  have d13 : (T.filter (fun t => F.df (n1 x t) = F.df (n3 t))).card ≤ P.card ^ 2 := by
    apply by_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [df, n1, n3] at a a'
    rw [hg.1, hg.2] at a; linarith
  have s14 : (T.filter (fun t => F.sm (n1 x t) = F.sm (n4 y t))).card ≤ P.card ^ 2 := by
    apply by_row; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [sm, n1, n4] at a a'
    rw [hg.1] at a; linarith
  have d14 : (T.filter (fun t => F.df (n1 x t) = F.df (n4 y t))).card ≤ P.card ^ 2 := by
    apply by_row; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [df, n1, n4] at a a'
    rw [hg.1] at a; linarith
  have s23 : (T.filter (fun t => F.sm (n2 t) = F.sm (n3 t))).card ≤ P.card ^ 2 := by
    apply by_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [sm, n2, n3] at a a'
    rw [hg.1, hg.2] at a; linarith
  have d23 : (T.filter (fun t => F.df (n2 t) = F.df (n3 t))).card ≤ P.card ^ 2 := by
    apply by_col; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [df, n2, n3] at a a'
    rw [hg.1, hg.2] at a; linarith
  have s24 : (T.filter (fun t => F.sm (n2 t) = F.sm (n4 y t))).card ≤ P.card ^ 2 := by
    apply by_row; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [sm, n2, n4] at a a'
    rw [hg.1, hg.2] at a; linarith
  have d24 : (T.filter (fun t => F.df (n2 t) = F.df (n4 y t))).card ≤ P.card ^ 2 := by
    apply by_row; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g1, Prod.mk.injEq] at hg
    simp only [df, n2, n4] at a a'
    rw [hg.1, hg.2] at a; linarith
  have s34 : (T.filter (fun t => F.sm (n3 t) = F.sm (n4 y t))).card ≤ P.card ^ 2 := by
    apply mid_row; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g2, Prod.mk.injEq] at hg
    simp only [sm, n3, n4] at a a'
    rw [hg.2] at a; linarith
  have d34 : (T.filter (fun t => F.df (n3 t) = F.df (n4 y t))).card ≤ P.card ^ 2 := by
    apply mid_row; intro t ht t' ht' hg
    have a := (mem_filter.1 ht).2; have a' := (mem_filter.1 ht').2
    simp only [g2, Prod.mk.injEq] at hg
    simp only [df, n3, n4] at a a'
    rw [hg.2] at a; linarith
  set A1 := T.filter (fun t => t.1 = t.2.1) with hA1
  set A2 := T.filter (fun t => t.2.1 = t.2.2) with hA2
  set A3 := T.filter (fun t => t.1 = t.2.2) with hA3
  set A4 := T.filter (fun t => F.sm (n1 x t) = F.sm (n2 t)) with hA4
  set A5 := T.filter (fun t => F.df (n1 x t) = F.df (n2 t)) with hA5
  set A6 := T.filter (fun t => F.sm (n1 x t) = F.sm (n3 t)) with hA6
  set A7 := T.filter (fun t => F.df (n1 x t) = F.df (n3 t)) with hA7
  set A8 := T.filter (fun t => F.sm (n1 x t) = F.sm (n4 y t)) with hA8
  set A9 := T.filter (fun t => F.df (n1 x t) = F.df (n4 y t)) with hA9
  set A10 := T.filter (fun t => F.sm (n2 t) = F.sm (n3 t)) with hA10
  set A11 := T.filter (fun t => F.df (n2 t) = F.df (n3 t)) with hA11
  set A12 := T.filter (fun t => F.sm (n2 t) = F.sm (n4 y t)) with hA12
  set A13 := T.filter (fun t => F.df (n2 t) = F.df (n4 y t)) with hA13
  set A14 := T.filter (fun t => F.sm (n3 t) = F.sm (n4 y t)) with hA14
  set A15 := T.filter (fun t => F.df (n3 t) = F.df (n4 y t)) with hA15
  have u2 := card_union_le (A1) A2
  have u3 := card_union_le (A1 ∪ A2) A3
  have u4 := card_union_le (A1 ∪ A2 ∪ A3) A4
  have u5 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4) A5
  have u6 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5) A6
  have u7 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6) A7
  have u8 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7) A8
  have u9 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8) A9
  have u10 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9) A10
  have u11 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9 ∪ A10) A11
  have u12 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9 ∪ A10 ∪ A11) A12
  have u13 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9 ∪ A10 ∪ A11 ∪ A12) A13
  have u14 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9 ∪ A10 ∪ A11 ∪ A12 ∪ A13) A14
  have u15 := card_union_le (A1 ∪ A2 ∪ A3 ∪ A4 ∪ A5 ∪ A6 ∪ A7 ∪ A8 ∪ A9 ∪ A10 ∪ A11 ∪ A12 ∪ A13 ∪ A14) A15
  have := card_le_card split
  omega

end Frame

end Queens.Rounding
