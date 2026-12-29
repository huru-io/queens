import Queens.Bounds.Rounding.Walk

/-!
# One augmentation step

For a rainbow packing with at most `η m` unmatched rows, the row, column, rectangle
and numerical bounds of `exists_walk` imply the existence of a nondegenerate walk.
We state the numerical hypotheses without division. The lower bound `θ` satisfies
`θ ρ (δ - η) ≤ δ (δ - η) - (z + β)`.
-/

namespace Queens.Rounding

open Finset

namespace Frame

variable {m : ℕ} {F : Frame m}

/-- Walks: triples of `P` whose four new cells all lie in `C`. -/
def walks (P C : Finset (Cell m)) (x y : Fin m) : Finset (Tri m) :=
  (P ×ˢ P ×ˢ P).filter (fun t => n1 x t ∈ C ∧ n2 t ∈ C ∧ n3 t ∈ C ∧ n4 y t ∈ C)

/-- From `s δ m ≤ ρ s U + K m²`, `s ≥ (δ - η) m > 0` and the numerical bound on
`θ`, deduce `θ m ≤ U`. -/
theorem high_bound {s U δ ρ θ K η M : ℝ} (hM : 0 ≤ M) (hρ : 0 < ρ) (hK : 0 ≤ K)
    (hφ : 0 < δ - η) (hs : (δ - η) * M ≤ s) (hspos : 0 < s)
    (h : s * (δ * M) ≤ ρ * s * U + K * M ^ 2)
    (hθ : θ * (ρ * (δ - η)) ≤ δ * (δ - η) - K) : θ * M ≤ U := by
  have h1 : (δ - η) * (K * M ^ 2) ≤ K * M * s := by
    have := mul_le_mul_of_nonneg_left hs (mul_nonneg hK hM)
    nlinarith
  have h2 : s * M * (θ * (ρ * (δ - η))) ≤ s * M * (δ * (δ - η) - K) :=
    mul_le_mul_of_nonneg_left hθ (mul_nonneg hspos.le hM)
  have h3 : (δ - η) * (s * (δ * M)) ≤ (δ - η) * (ρ * s * U + K * M ^ 2) :=
    mul_le_mul_of_nonneg_left h hφ.le
  have key : (δ - η) * ρ * s * (θ * M) ≤ (δ - η) * ρ * s * U := by nlinarith
  have pos : 0 < (δ - η) * ρ * s := by positivity
  exact le_of_mul_le_mul_left key pos

theorem exists_walk {P C : Finset (Cell m)} (hP : F.Rainbow P) {x y : Fin m}
    {δ ρ z β η θ : ℝ} (hβ : 0 ≤ β) (hρ : 0 < ρ) (hzβ : 0 ≤ z + β)
    (hrow : ∀ i, δ * m ≤ ((C.filter (fun e => e.1 = i)).card : ℝ))
    (hcol : ∀ j, δ * m ≤ ((C.filter (fun e => e.2 = j)).card : ℝ))
    (hrect : ∀ X Y : Finset (Fin m),
      ((C.filter (fun e => e.1 ∈ X ∧ e.2 ∈ Y)).card : ℝ) ≤
        ρ * X.card * Y.card + z * (m : ℝ) ^ 2)
    (hu : ((m - P.card : ℕ) : ℝ) ≤ η * m)
    (hφ : 0 < δ - η)
    (hθ : θ * (ρ * (δ - η)) ≤ δ * (δ - η) - (z + β))
    (hwin : 15 < (2 * (θ - η) - 1) * β ^ 2 * m) :
    ∃ t ∈ walks P C x y, ¬ F.Bad x y t := by
  classical
  have hm : (0 : ℝ) < m := by
    by_contra h
    have h0 : (m : ℝ) = 0 := le_antisymm (not_lt.1 h) (Nat.cast_nonneg _)
    rw [h0, mul_zero] at hwin
    linarith
  have hM : (0 : ℝ) ≤ m := hm.le
  have hPm : P.card ≤ m := hP.card_le
  set u : ℝ := ((m - P.card : ℕ) : ℝ) with hu_def
  -- clean cells at row x give matched columns
  set I := P.filter (fun a => (x, a.2) ∈ C) with hI
  have hIP : I ⊆ P := filter_subset _ _
  have hIcard : (δ - η) * m ≤ (I.card : ℝ) := by
    set Y := (C.filter (fun e => e.1 = x)).image Prod.snd with hYd
    have hY : Y.card = (C.filter (fun e => e.1 = x)).card := by
      apply card_image_of_injOn
      intro e he f hf h
      exact Prod.ext ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm) h
    have h1 := cols_matched hP Y
    have h2 : P.filter (fun a => a.2 ∈ Y) ⊆ I := by
      intro a ha
      obtain ⟨ha, hy'⟩ := mem_filter.1 ha
      obtain ⟨e, he, hea⟩ := mem_image.1 hy'
      obtain ⟨heC, hex⟩ := mem_filter.1 he
      refine mem_filter.2 ⟨ha, ?_⟩
      have : (x, a.2) = e := Prod.ext hex.symm hea.symm
      rw [this]; exact heC
    have h3 := card_le_card h2
    have h5 := hrow x
    rw [← hY] at h5
    have h4 : (Y.card : ℝ) ≤ I.card + u := by
      have := (Nat.cast_le (α := ℝ)).2 (h1.trans (Nat.add_le_add_right h3 _))
      rwa [Nat.cast_add] at this
    linarith
  -- clean cells at column y give matched rows
  set J := P.filter (fun d => (d.1, y) ∈ C) with hJ
  have hJP : J ⊆ P := filter_subset _ _
  have hJcard : (δ - η) * m ≤ (J.card : ℝ) := by
    set Y := (C.filter (fun e => e.2 = y)).image Prod.fst with hYd
    have hY : Y.card = (C.filter (fun e => e.2 = y)).card := by
      apply card_image_of_injOn
      intro e he f hf h
      exact Prod.ext h ((mem_filter.1 he).2.trans (mem_filter.1 hf).2.symm)
    have h1 := rows_matched hP Y
    have h2 : P.filter (fun a => a.1 ∈ Y) ⊆ J := by
      intro a ha
      obtain ⟨ha, hy'⟩ := mem_filter.1 ha
      obtain ⟨e, he, hea⟩ := mem_image.1 hy'
      obtain ⟨heC, hex⟩ := mem_filter.1 he
      refine mem_filter.2 ⟨ha, ?_⟩
      have : (a.1, y) = e := Prod.ext hea.symm hex.symm
      rw [this]; exact heC
    have h3 := card_le_card h2
    have h5 := hcol y
    rw [← hY] at h5
    have h4 : (Y.card : ℝ) ≤ J.card + u := by
      have := (Nat.cast_le (α := ℝ)).2 (h1.trans (Nat.add_le_add_right h3 _))
      rwa [Nat.cast_add] at this
    linarith
  -- rows of I and columns of J
  set S := I.image Prod.fst with hSd
  have hS : S.card = I.card := by
    apply card_image_of_injOn
    intro e he f hf h
    exact hP.eq_of_row (hIP he) (hIP hf) h
  set T := J.image Prod.snd with hTd
  have hT : T.card = J.card := by
    apply card_image_of_injOn
    intro e he f hf h
    exact hP.eq_of_col (hJP he) (hJP hf) h
  have hφm : 0 < (δ - η) * m := mul_pos hφ hm
  -- high columns and high rows
  set U := univ.filter (fun j => β * m ≤
          ((C.filter (fun e => e.1 ∈ S ∧ e.2 = j)).card : ℝ)) with hUd
  set V := univ.filter (fun i => β * m ≤
          ((C.filter (fun e => e.1 = i ∧ e.2 ∈ T)).card : ℝ)) with hVd
  have hU : θ * m ≤ (U.card : ℝ) := by
    have h := high_cols C S hβ hrow hrect
    rw [hS] at h
    exact high_bound hM hρ hzβ hφ hIcard (lt_of_lt_of_le hφm hIcard) h hθ
  have hV : θ * m ≤ (V.card : ℝ) := by
    have h := high_rows C T hβ hcol hrect
    rw [hT] at h
    have h' : (J.card : ℝ) * (δ * m) ≤ ρ * J.card * V.card + (z + β) * (m : ℝ) ^ 2 := by
      linarith
    exact high_bound hM hρ hzβ hφ hJcard (lt_of_lt_of_le hφm hJcard) h' hθ
  set Hc := P.filter (fun b => b.2 ∈ U) with hHc
  set Hr := P.filter (fun b => b.1 ∈ V) with hHr
  have hHc_card : (θ - η) * m ≤ (Hc.card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 (cols_matched hP U)
    rw [Nat.cast_add] at this
    linarith
  have hHr_card : (θ - η) * m ≤ (Hr.card : ℝ) := by
    have := (Nat.cast_le (α := ℝ)).2 (rows_matched hP V)
    rw [Nat.cast_add] at this
    linarith
  set Hb := Hc ∩ Hr with hHb
  have hHb_card : (2 * (θ - η) - 1) * m ≤ (Hb.card : ℝ) := by
    have e := card_inter_add_card_union Hc Hr
    have hu' : (Hc ∪ Hr).card ≤ m :=
      (card_le_card (union_subset (filter_subset _ _) (filter_subset _ _))).trans hPm
    have e' : ((Hb.card : ℕ) : ℝ) + ((Hc ∪ Hr).card : ℝ) = Hc.card + Hr.card := by
      exact_mod_cast e
    have : ((Hc ∪ Hr).card : ℝ) ≤ m := by exact_mod_cast hu'
    linarith
  -- the two middle choices
  let A : Cell m → Finset (Cell m) := fun b => I.filter (fun a => (a.1, b.2) ∈ C)
  let B : Cell m → Finset (Cell m) := fun b => J.filter (fun d => (b.1, d.2) ∈ C)
  have hA : ∀ b ∈ Hb, β * m ≤ ((A b).card : ℝ) := by
    intro b hb
    have hbU : b.2 ∈ U := (mem_filter.1 (mem_inter.1 hb).1).2
    have h1 := (mem_filter.1 hbU).2
    have sub : C.filter (fun e => e.1 ∈ S ∧ e.2 = b.2) ⊆
        (A b).image (fun a => (a.1, b.2)) := by
      intro e he
      obtain ⟨heC, heS, heb⟩ := mem_filter.1 he
      obtain ⟨a, ha, hae⟩ := mem_image.1 heS
      refine mem_image.2 ⟨a, mem_filter.2 ⟨ha, ?_⟩, Prod.ext hae heb.symm⟩
      have : (a.1, b.2) = e := Prod.ext hae heb.symm
      rw [this]; exact heC
    have := (card_le_card sub).trans card_image_le
    exact h1.trans (by exact_mod_cast this)
  have hB : ∀ b ∈ Hb, β * m ≤ ((B b).card : ℝ) := by
    intro b hb
    have hbV : b.1 ∈ V := (mem_filter.1 (mem_inter.1 hb).2).2
    have h1 := (mem_filter.1 hbV).2
    have sub : C.filter (fun e => e.1 = b.1 ∧ e.2 ∈ T) ⊆
        (B b).image (fun d => (b.1, d.2)) := by
      intro e he
      obtain ⟨heC, heb, heT⟩ := mem_filter.1 he
      obtain ⟨d, hd, hde⟩ := mem_image.1 heT
      refine mem_image.2 ⟨d, mem_filter.2 ⟨hd, ?_⟩, Prod.ext heb.symm hde⟩
      have : (b.1, d.2) = e := Prod.ext heb.symm hde
      rw [this]; exact heC
    have := (card_le_card sub).trans card_image_le
    exact h1.trans (by exact_mod_cast this)
  -- many walks
  have hwalks : ∑ b ∈ Hb, ((A b).card * (B b).card : ℕ) ≤ (walks P C x y).card := by
    have hsig : ∑ b ∈ Hb, ((A b).card * (B b).card : ℕ) =
        (Hb.sigma (fun b => A b ×ˢ B b)).card := by
      rw [card_sigma]; simp only [card_product]
    rw [hsig]
    refine card_le_card_of_injOn (fun p => (p.2.1, p.1, p.2.2)) ?_ ?_
    · intro p hp
      obtain ⟨hb, hp2⟩ := mem_sigma.1 hp
      obtain ⟨ha, hd⟩ := mem_product.1 hp2
      obtain ⟨haI, hab⟩ := mem_filter.1 ha
      obtain ⟨hdJ, hbd⟩ := mem_filter.1 hd
      have hbP : p.1 ∈ P := (mem_filter.1 (mem_inter.1 hb).1).1
      refine mem_filter.2 ⟨mem_product.2 ⟨hIP haI, mem_product.2 ⟨hbP, hJP hdJ⟩⟩,
        (mem_filter.1 haI).2, hab, hbd, (mem_filter.1 hdJ).2⟩
    · intro p _ q _ h
      simp only [Prod.mk.injEq] at h
      obtain ⟨p1, p2⟩ := p
      obtain ⟨q1, q2⟩ := q
      simp only at h
      obtain ⟨h1, h2, h3⟩ := h
      subst h2
      have : p2 = q2 := Prod.ext h1 h3
      subst this
      rfl
  have hprod : ∀ b ∈ Hb, (β * m) ^ 2 ≤ (((A b).card * (B b).card : ℕ) : ℝ) := by
    intro b hb
    rw [Nat.cast_mul, pow_two]
    exact mul_le_mul (hA b hb) (hB b hb) (mul_nonneg hβ hM) (Nat.cast_nonneg _)
  have hsum : (Hb.card : ℝ) * (β * m) ^ 2 ≤ ((walks P C x y).card : ℝ) := by
    calc (Hb.card : ℝ) * (β * m) ^ 2 = ∑ _b ∈ Hb, (β * m) ^ 2 := by
          rw [sum_const, nsmul_eq_mul]
      _ ≤ ∑ b ∈ Hb, (((A b).card * (B b).card : ℕ) : ℝ) := sum_le_sum hprod
      _ = ((∑ b ∈ Hb, ((A b).card * (B b).card : ℕ) : ℕ) : ℝ) := by rw [Nat.cast_sum]
      _ ≤ _ := by exact_mod_cast hwalks
  -- few degenerate walks
  have hbad := card_bad (F := F) x y hP (walks P C x y) (filter_subset _ _)
  have hbad' : (((walks P C x y).filter (F.Bad x y)).card : ℝ) ≤ 15 * (m : ℝ) ^ 2 := by
    have : 15 * P.card ^ 2 ≤ 15 * m ^ 2 := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hPm 2)
    exact_mod_cast hbad.trans this
  have hmany : 15 * (m : ℝ) ^ 2 < (walks P C x y).card := by
    have h1 : (2 * (θ - η) - 1) * m * (β * m) ^ 2 ≤ (Hb.card : ℝ) * (β * m) ^ 2 :=
      mul_le_mul_of_nonneg_right hHb_card (sq_nonneg _)
    have h2 : 15 * (m : ℝ) ^ 2 < (2 * (θ - η) - 1) * β ^ 2 * m * (m : ℝ) ^ 2 :=
      mul_lt_mul_of_pos_right hwin (by positivity)
    nlinarith
  by_contra hno
  push Not at hno
  have : (walks P C x y).filter (F.Bad x y) = walks P C x y := by
    apply filter_true_of_mem
    intro t ht
    exact hno t ht
  rw [this] at hbad'
  linarith

/-- A compatibility from its four parts. -/
theorem mk_compat {e f : Cell m} (h1 : e.1 ≠ f.1) (h2 : e.2 ≠ f.2)
    (h3 : F.sm e ≠ F.sm f) (h4 : F.df e ≠ F.df f) : F.Compat e f :=
  ⟨h1, h2, fun h => h.elim h3 h4⟩

/-- Four pairwise compatible cells form a rainbow set. -/
theorem rainbow_four {e1 e2 e3 e4 : Cell m}
    (h12 : F.Compat e1 e2) (h13 : F.Compat e1 e3) (h14 : F.Compat e1 e4)
    (h23 : F.Compat e2 e3) (h24 : F.Compat e2 e4) (h34 : F.Compat e3 e4) :
    F.Rainbow {e1, e2, e3, e4} := by
  intro e he f hf hne
  simp only [coe_insert, coe_singleton, Set.mem_insert_iff,
    Set.mem_singleton_iff] at he hf
  rcases he with rfl | rfl | rfl | rfl <;> rcases hf with rfl | rfl | rfl | rfl <;>
    first
    | exact absurd rfl hne
    | assumption
    | exact compat_comm F h12 | exact compat_comm F h13 | exact compat_comm F h14
    | exact compat_comm F h23 | exact compat_comm F h24 | exact compat_comm F h34

variable (x y : Fin m)

/-- The four new cells. -/
def newCells (t : Tri m) : Finset (Cell m) := {n1 x t, n2 t, n3 t, n4 y t}

/-- The augmented set: drop `a, b, d`, add the four new cells. -/
def augment (P : Finset (Cell m)) (t : Tri m) : Finset (Cell m) :=
  (P \ {t.1, t.2.1, t.2.2}) ∪ newCells x y t

variable {x y}

theorem augment_step {P C : Finset (Cell m)} (hP : F.Rainbow P)
    (hC : ∀ e ∈ C, ∀ f ∈ P, ¬ F.Clash e f)
    (hx : ∀ f ∈ P, f.1 ≠ x) (hy : ∀ f ∈ P, f.2 ≠ y)
    {t : Tri m} (ht : t ∈ walks P C x y) (hgood : ¬ F.Bad x y t) :
    F.Rainbow (augment x y P t) ∧ (augment x y P t).card = P.card + 1 ∧
      augment x y P t ⊆ P ∪ C := by
  classical
  obtain ⟨a, b, d⟩ := t
  obtain ⟨hmem, c1, c2, c3, c4⟩ := mem_filter.1 ht
  simp only [mem_product] at hmem
  obtain ⟨ha, hb, hd⟩ := hmem
  simp only [Bad, not_or] at hgood
  obtain ⟨nab, nbd, nad, s12, d12, s13, d13, s14, d14, s23, d23, s24, d24,
    s34, d34⟩ := hgood
  simp only [n1, n2, n3, n4] at c1 c2 c3 c4 s12 d12 s13 d13 s14 d14 s23 d23 s24 d24 s34 d34
  -- rows and columns of the new cells are distinct
  have row_ne : ∀ {e f : Cell m}, e ∈ P → f ∈ P → e ≠ f → e.1 ≠ f.1 :=
    fun he hf hne h => hne (hP.eq_of_row he hf h)
  have col_ne : ∀ {e f : Cell m}, e ∈ P → f ∈ P → e ≠ f → e.2 ≠ f.2 :=
    fun he hf hne h => hne (hP.eq_of_col he hf h)
  have xa : x ≠ a.1 := fun h => hx a ha h.symm
  have xb : x ≠ b.1 := fun h => hx b hb h.symm
  have xd : x ≠ d.1 := fun h => hx d hd h.symm
  have ya : a.2 ≠ y := hy a ha
  have yb : b.2 ≠ y := hy b hb
  have yd : d.2 ≠ y := hy d hd
  have r_ab := row_ne ha hb nab
  have r_bd := row_ne hb hd nbd
  have r_ad := row_ne ha hd nad
  have c_ab := col_ne ha hb nab
  have c_bd := col_ne hb hd nbd
  have c_ad := col_ne ha hd nad
  have hnew : F.Rainbow (newCells x y (a, b, d)) := by
    unfold newCells n1 n2 n3 n4
    exact rainbow_four (mk_compat xa c_ab s12 d12) (mk_compat xb c_ad s13 d13)
      (mk_compat xd ya s14 d14) (mk_compat r_ab c_bd s23 d23)
      (mk_compat r_ad yb s24 d24) (mk_compat r_bd yd s34 d34)
  have hnewC : newCells x y (a, b, d) ⊆ C := by
    intro e he
    simp only [newCells, n1, n2, n3, n4, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl <;> assumption
  -- a new cell lying in `P` is one of the removed cells
  have new_old : ∀ e ∈ newCells x y (a, b, d), e ∈ P → e = a ∨ e = b ∨ e = d := by
    intro e he heP
    simp only [newCells, n1, n2, n3, n4, mem_insert, mem_singleton] at he
    rcases he with rfl | rfl | rfl | rfl
    · exact Or.inl (hP.eq_of_col heP ha rfl)
    · exact Or.inl (hP.eq_of_row heP ha rfl)
    · exact Or.inr (Or.inl (hP.eq_of_row heP hb rfl))
    · exact Or.inr (Or.inr (hP.eq_of_row heP hd rfl))
  set O := P \ {a, b, d} with hO
  have hOP : O ⊆ P := sdiff_subset
  have hdisj : Disjoint O (newCells x y (a, b, d)) := by
    rw [disjoint_left]
    intro e heO henew
    obtain ⟨heP, hne⟩ := mem_sdiff.1 heO
    apply hne
    simp only [mem_insert, mem_singleton]
    exact new_old e henew heP
  refine ⟨?_, ?_, ?_⟩
  · -- rainbow
    show F.Rainbow (O ∪ newCells x y (a, b, d))
    unfold Rainbow
    rw [coe_union, Set.pairwise_union_of_symm]
    refine ⟨hP.mono hOP, hnew, ?_⟩
    intro e heO f hf hne
    have heO' : e ∈ O := heO
    have hf' : f ∈ newCells x y (a, b, d) := hf
    obtain ⟨heP, hnot⟩ := mem_sdiff.1 heO'
    simp only [mem_insert, mem_singleton, not_or] at hnot
    obtain ⟨nea, neb, ned⟩ := hnot
    have hcl : ¬ F.Clash e f := fun h => hC f (hnewC hf') e heP ((clash_comm F).1 h)
    have ex : e.1 ≠ x := hx e heP
    have ey : e.2 ≠ y := hy e heP
    simp only [newCells, n1, n2, n3, n4, mem_insert, mem_singleton] at hf'
    rcases hf' with rfl | rfl | rfl | rfl
    · exact ⟨ex, col_ne (f := a) heP ha nea, hcl⟩
    · exact ⟨row_ne (f := a) heP ha nea, col_ne (f := b) heP hb neb, hcl⟩
    · exact ⟨row_ne (f := b) heP hb neb, col_ne (f := d) heP hd ned, hcl⟩
    · exact ⟨row_ne (f := d) heP hd ned, ey, hcl⟩
  · -- cardinality
    show (O ∪ newCells x y (a, b, d)).card = P.card + 1
    rw [card_union_of_disjoint hdisj]
    have h3 : ({a, b, d} : Finset (Cell m)).card = 3 := by
      rw [card_insert_of_notMem, card_insert_of_notMem, card_singleton]
      · simpa using nbd
      · simp only [mem_insert, mem_singleton, not_or]; exact ⟨nab, nad⟩
    have hsub : ({a, b, d} : Finset (Cell m)) ⊆ P := by
      intro e he
      simp only [mem_insert, mem_singleton] at he
      rcases he with rfl | rfl | rfl <;> assumption
    have h4 : (newCells x y (a, b, d)).card = 4 := by
      unfold newCells n1 n2 n3 n4
      rw [card_insert_of_notMem, card_insert_of_notMem, card_insert_of_notMem,
        card_singleton]
      · simp only [mem_singleton, Prod.mk.injEq, not_and]
        exact fun h => absurd h r_bd
      · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
        exact ⟨fun h => absurd h r_ab, fun h => absurd h r_ad⟩
      · simp only [mem_insert, mem_singleton, Prod.mk.injEq, not_or, not_and]
        exact ⟨fun h => absurd h xa, fun h => absurd h xb, fun h => absurd h xd⟩
    have hle : 3 ≤ P.card := h3 ▸ card_le_card hsub
    rw [card_sdiff_of_subset hsub, h3, h4]
    omega
  · -- containment
    show O ∪ newCells x y (a, b, d) ⊆ P ∪ C
    exact union_subset_union hOP hnewC

end Frame

end Queens.Rounding
