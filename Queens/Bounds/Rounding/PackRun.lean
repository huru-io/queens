import Queens.Bounds.Rounding.Pack
import Mathlib.Tactic.FieldSimp

/-!
# Monotone packing: one good move, then the whole run

`good_move`: while at least `η m` rows are unmatched and the potential is below
`λ² m³`, either some singleton move does not raise the potential, or some real
move raises it by at most the factor `1 + C/m` plus `C m`. The target after
`s` unmatched rows is `a s³` (that is `D₀ (s/m)³` with `a = D₀/m³`).
-/

namespace Queens.Rounding

open Finset

set_option linter.unusedSectionVars false

namespace Lin

variable {α V : Type*} [DecidableEq α] [DecidableEq V] {G : Lin α V} {w : α → ℝ}

/-- Total weight read off a set of row labels, one per cell. -/
theorem mass_eq_rows (A : Finset α) (Rw : Finset V)
    (hR : ∀ f ∈ A, #(Rw.filter (fun v => v ∈ G.labs f)) = 1) :
    mass w A = ∑ v ∈ Rw, G.deg w A v := by
  unfold mass deg
  rw [sum_comm' (t' := A) (s' := fun f => Rw.filter (fun v => v ∈ G.labs f))]
  · refine sum_congr rfl fun f hf => ?_
    rw [sum_const, hR f hf]; simp
  · intro v f; simp only [mem_filter]; tauto

theorem eps_of_mem {A : Finset α} {Ax : Finset V} {T : ℝ} {v : V} (hv : v ∈ Ax) :
    G.eps w A Ax T v = G.deg w A v - T := by
  unfold eps ef; rw [ite_eq_left hv]

/-- Absolute error vanishes off the relevant labels. -/
theorem eps_eq_zero {A : Finset α} {Ax : Finset V} {T T' : ℝ} {v : V} (hv : v ∉ Ax)
    (hT : T' ≤ T) (hd : G.deg w A v ≤ T') : G.eps w A Ax T v = 0 := by
  unfold eps; exact ef_zero _ (by linarith) hv

theorem Hs_sq_le (U : Finset V) (A : Finset α) (Ax : Finset V) (T T' : ℝ) (hT : T' ≤ T) :
    (G.Hs w U A Ax T) ^ 2 ≤
      #(U.filter (fun v => v ∈ Ax ∨ T' < G.deg w A v)) * G.Phi w U A Ax T := by
  have hsplit : G.Hs w U A Ax T =
      ∑ v ∈ U.filter (fun v => v ∈ Ax ∨ T' < G.deg w A v), |G.eps w A Ax T v| := by
    unfold Hs
    rw [sum_filter]
    refine sum_congr rfl fun v _ => ?_
    split_ifs with h
    · rfl
    · push Not at h
      rw [eps_eq_zero h.1 hT h.2, abs_zero]
  rw [hsplit]
  refine (sq_sum_le_card_mul_sum_sq).trans ?_
  simp only [sq_abs]
  refine mul_le_mul_of_nonneg_left ?_ (by positivity)
  unfold Phi
  refine sum_le_sum_of_subset_of_nonneg (filter_subset (fun v => v ∈ Ax ∨ T' < G.deg w A v) U)
    fun v _ _ => ?_
  positivity

set_option maxHeartbeats 1000000 in
/-- **One good move.** -/
theorem good_move (U : Finset V) (A : Finset α) (Ax Rw : Finset V) (a : ℝ) (s m : ℕ)
    (κ lam K C : ℝ)
    (hU : ∀ f ∈ A, G.labs f ⊆ U) (hw : ∀ f ∈ A, 0 < w f ∧ w f ≤ 1)
    (hAx : ∀ f ∈ A, G.lab f 0 ∈ Ax ∧ G.lab f 1 ∈ Ax) (hAxU : Ax ⊆ U)
    (hRw : Rw ⊆ Ax) (hRwc : #Rw = s)
    (hR1 : ∀ f ∈ A, #(Rw.filter (fun v => v ∈ G.labs f)) = 1)
    (hAxc : #Ax ≤ 2 * m) (hdeg : ∀ v, G.deg w A v ≤ m)
    (ha : 0 ≤ a) (ham : a * (m : ℝ) ^ 2 ≤ 1) (hs1 : 1 ≤ s) (hsm : s ≤ m)
    (hκ0 : 0 < κ) (hκ : κ * m ≤ a * ((s : ℝ) - 1) ^ 3) (hK : 2 + 2 / κ ≤ K)
    (hlam : 0 < lam) (hlam2 : 2 * lam * (m : ℝ) ^ 2 ≤ a * (s : ℝ) ^ 4)
    (hC1 : 17 * K ≤ C * lam) (hC2 : 16 * K + 15 ≤ C * lam)
    (hΦ : G.Phi w U A Ax (a * (s : ℝ) ^ 3) ≤ lam ^ 2 * (m : ℝ) ^ 3) :
    A.Nonempty ∧
      ((∃ g ∈ G.single w U A Ax (a * (s : ℝ) ^ 3),
          G.Phi w U (G.drop A g) Ax (a * (s : ℝ) ^ 3) ≤ G.Phi w U A Ax (a * (s : ℝ) ^ 3)) ∨
        (∃ e ∈ A, G.Phi w U (G.kill A e) (G.cut Ax e) (a * ((s : ℝ) - 1) ^ 3) ≤
          (1 + C / m) * G.Phi w U A Ax (a * (s : ℝ) ^ 3) + C * m)) := by
  have hw0 : ∀ f ∈ A, 0 ≤ w f := fun f hf => (hw f hf).1.le
  have hs1' : (1 : ℝ) ≤ s := by exact_mod_cast hs1
  have hsm' : (s : ℝ) ≤ m := by exact_mod_cast hsm
  have hm1 : (1 : ℝ) ≤ m := hs1'.trans hsm'
  -- the targets
  set T := a * (s : ℝ) ^ 3 with hTdef
  set T' := a * ((s : ℝ) - 1) ^ 3 with hT'def
  set Φ := G.Phi w U A Ax T with hΦdef
  set H := G.Hs w U A Ax T with hHdef
  set W := mass w A with hWdef
  have hT'0 : 0 ≤ T' := mul_nonneg ha (pow_nonneg (by linarith) _)
  have hh_eq : T - T' = a * (3 * (s : ℝ) ^ 2 - 3 * s + 1) := by rw [hTdef, hT'def]; ring
  have hq : 0 ≤ 3 * (s : ℝ) ^ 2 - 3 * s + 1 := by nlinarith
  have hh0 : 0 ≤ T - T' := by rw [hh_eq]; positivity
  have has2 : a * (s : ℝ) ^ 2 ≤ 1 :=
    le_trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by linarith) hsm' 2) ha) ham
  have hh3 : T - T' ≤ 3 := by rw [hh_eq]; nlinarith
  have hTm : T ≤ m := by
    have : T = (a * (s : ℝ) ^ 2) * s := by rw [hTdef]; ring
    rw [this]; nlinarith
  have hT0 : 0 ≤ T := by positivity
  have hΦ0 : 0 ≤ Φ := sum_nonneg fun v _ => sq_nonneg _
  have hH0 : 0 ≤ H := sum_nonneg fun v _ => abs_nonneg _
  -- rows
  have hWrows := mass_eq_rows (w := w) A Rw hR1
  have hdev : W - s * T = ∑ v ∈ Rw, G.eps w A Ax T v := by
    rw [hWdef, hWrows]
    have : ∑ v ∈ Rw, G.eps w A Ax T v = ∑ v ∈ Rw, (G.deg w A v - T) :=
      sum_congr rfl fun v hv => eps_of_mem (hRw hv)
    rw [this, sum_sub_distrib, sum_const, hRwc, nsmul_eq_mul]
  have hdevH : |W - s * T| ≤ H := by
    rw [hdev]
    refine (abs_sum_le_sum_abs _ _).trans ?_
    exact sum_le_sum_of_subset_of_nonneg (hRw.trans hAxU) fun v _ _ => abs_nonneg _
  have hdevsq : (W - s * T) ^ 2 ≤ m * Φ := by
    rw [hdev]
    refine (sq_sum_le_card_mul_sum_sq).trans ?_
    rw [hRwc]
    refine mul_le_mul hsm' ?_ (sum_nonneg fun v _ => sq_nonneg _) (by positivity)
    exact sum_le_sum_of_subset_of_nonneg (hRw.trans hAxU) fun v _ _ => sq_nonneg _
  have hsT : s * T = a * (s : ℝ) ^ 4 := by rw [hTdef]; ring
  have hWlow : lam * (m : ℝ) ^ 2 ≤ W := by
    have h1 : (W - s * T) ^ 2 ≤ (lam * (m : ℝ) ^ 2) ^ 2 := by
      calc _ ≤ m * Φ := hdevsq
        _ ≤ m * (lam ^ 2 * (m : ℝ) ^ 3) := mul_le_mul_of_nonneg_left hΦ (by positivity)
        _ = _ := by ring
    have h2 := abs_le_of_sq_le_sq' h1 (by positivity)
    linarith [h2.1]
  have hWpos : 0 < W := lt_of_lt_of_le (by positivity) hWlow
  have hne : A.Nonempty := by
    rcases A.eq_empty_or_nonempty with h | h
    · rw [hWdef, h, mass, sum_empty] at hWpos; exact absurd hWpos (lt_irrefl 0)
    · exact h
  have hWup : W ≤ (m : ℝ) ^ 2 := by
    rw [hWdef, hWrows]
    calc ∑ v ∈ Rw, G.deg w A v ≤ ∑ _v ∈ Rw, (m : ℝ) := sum_le_sum fun v _ => hdeg v
      _ = s * m := by rw [sum_const, hRwc, nsmul_eq_mul]
      _ ≤ (m : ℝ) ^ 2 := by nlinarith
  -- relevant labels
  have hrel : (#(U.filter (fun v => v ∈ Ax ∨ T' < G.deg w A v)) : ℝ) ≤ K * m := by
    have hsub : U.filter (fun v => v ∈ Ax ∨ T' < G.deg w A v) ⊆
        Ax ∪ U.filter (fun v => v ∉ Ax ∧ T' < G.deg w A v) := by
      intro v hv
      simp only [mem_filter, mem_union] at hv ⊢
      by_cases hx : v ∈ Ax
      · exact Or.inl hx
      · exact Or.inr ⟨hv.1, hx, hv.2.resolve_left hx⟩
    have hc := (card_le_card hsub).trans (card_union_le _ _)
    have hoff : (#(U.filter (fun v => v ∉ Ax ∧ T' < G.deg w A v)) : ℝ) * (κ * m) ≤
        2 * (m : ℝ) ^ 2 := by
      calc _ ≤ (#(U.filter (fun v => v ∉ Ax ∧ T' < G.deg w A v)) : ℝ) * T' :=
            mul_le_mul_of_nonneg_left hκ (by positivity)
        _ ≤ ∑ v ∈ U.filter (fun v => v ∉ Ax ∧ T' < G.deg w A v), G.deg w A v := by
            rw [← nsmul_eq_mul, ← sum_const]
            exact sum_le_sum fun v hv => (mem_filter.1 hv).2.2.le
        _ ≤ ∑ v ∈ U.filter (fun v => v ∉ Ax), G.deg w A v := by
            refine sum_le_sum_of_subset_of_nonneg ?_ fun v _ _ => deg_nonneg A v hw0
            intro v hv; simp only [mem_filter] at hv ⊢; exact ⟨hv.1, hv.2.1⟩
        _ ≤ 2 * W := sum_deg_off U A Ax hw0 hAx
        _ ≤ 2 * (m : ℝ) ^ 2 := by linarith
    have hoff' : (#(U.filter (fun v => v ∉ Ax ∧ T' < G.deg w A v)) : ℝ) ≤ 2 / κ * m := by
      rw [div_mul_eq_mul_div, le_div_iff₀ hκ0]
      have : (#(U.filter (fun v => v ∉ Ax ∧ T' < G.deg w A v)) : ℝ) * κ * m ≤ 2 * m * m := by
        nlinarith
      nlinarith
    have hAxc' : (#Ax : ℝ) ≤ 2 * m := by exact_mod_cast hAxc
    have hc' : (#(U.filter (fun v => v ∈ Ax ∨ T' < G.deg w A v)) : ℝ) ≤
        #Ax + #(U.filter (fun v => v ∉ Ax ∧ T' < G.deg w A v)) := by exact_mod_cast hc
    have hKm : (2 + 2 / κ) * m ≤ K * m := mul_le_mul_of_nonneg_right hK (by positivity)
    linarith
  have hHsq : H ^ 2 ≤ K * m * Φ := by
    refine (Hs_sq_le U A Ax T T' (by linarith)).trans ?_
    exact mul_le_mul_of_nonneg_right hrel hΦ0
  -- the gap
  have hgap : ∀ v ∈ U, |(T - T') * (W - G.deg w A v) - 3 * T ^ 2| ≤ 3 * H + 6 * m := by
    intro v _
    have hd0 := deg_nonneg (G := G) A v hw0
    have hdm := hdeg v
    have e1 : (T - T') * (W - G.deg w A v) - 3 * T ^ 2 =
        (T - T') * (W - s * T) - T * (a * (3 * (s : ℝ) ^ 2 - s)) - (T - T') * G.deg w A v := by
      rw [hh_eq, hTdef]; ring
    have b1 : |(T - T') * (W - s * T)| ≤ 3 * H := by
      rw [abs_mul, abs_of_nonneg hh0]
      exact mul_le_mul hh3 hdevH (abs_nonneg _) (by norm_num)
    have q1 : a * (3 * (s : ℝ) ^ 2 - s) = 3 * (a * (s : ℝ) ^ 2) - a * s := by ring
    have q2 : 0 ≤ a * (s : ℝ) := mul_nonneg ha (by linarith)
    have b2a : 0 ≤ a * (3 * (s : ℝ) ^ 2 - s) := by
      rw [show a * (3 * (s : ℝ) ^ 2 - s) = (a * s) * (3 * s - 1) by ring]
      exact mul_nonneg q2 (by linarith)
    have b2b : a * (3 * (s : ℝ) ^ 2 - s) ≤ 3 := by rw [q1]; linarith
    have b2 : 0 ≤ T * (a * (3 * (s : ℝ) ^ 2 - s)) ∧ T * (a * (3 * (s : ℝ) ^ 2 - s)) ≤ 3 * m :=
      ⟨mul_nonneg hT0 b2a, by
        have := mul_le_mul hTm b2b b2a (by linarith); linarith⟩
    have b3 : 0 ≤ (T - T') * G.deg w A v ∧ (T - T') * G.deg w A v ≤ 3 * m :=
      ⟨mul_nonneg hh0 hd0, by
        have := mul_le_mul hh3 hdm hd0 (by norm_num); linarith⟩
    rw [e1, abs_le]
    have h1 := abs_le.1 b1
    exact ⟨by linarith only [h1.1, b2.2, b3.2], by linarith only [h1.2, b2.1, b3.1, hm1]⟩
  -- the drift
  have hdr := drift (G := G) (w := w) U A Ax T (T - T') m (3 * H + 6 * m) (K * m) hU hw hAx hh0 hh3
    (by linarith) (fun v _ => hdeg v) hgap (by rw [sub_sub_cancel]; exact hrel)
  rw [sub_sub_cancel] at hdr
  set B := 17 * K * m * Φ + (16 * K + 15) * (m : ℝ) ^ 3 with hBdef
  have hK0 : 0 ≤ K := by
    have : 0 ≤ 2 / κ := by positivity
    linarith
  have hB : 2 * H * (3 * H + 6 * m + H + 3 * m) + 16 * (K * m) * W + 6 * T * W ≤ B := by
    have i1 : 18 * m * H ≤ 9 * (m : ℝ) ^ 2 + 9 * H ^ 2 := by nlinarith [sq_nonneg ((m : ℝ) - H)]
    have i2 : 16 * (K * m) * W ≤ 16 * K * (m : ℝ) ^ 3 := by
      have : 0 ≤ K * m := by positivity
      nlinarith
    have i3 : 6 * T * W ≤ 6 * (m : ℝ) ^ 3 := by
      have := mul_le_mul hTm hWup hWpos.le (by positivity)
      nlinarith
    have i4 : 9 * (m : ℝ) ^ 2 ≤ 9 * (m : ℝ) ^ 3 := by nlinarith
    nlinarith
  have hB0 : 0 ≤ B := by positivity
  have hBW : B / W ≤ C / m * Φ + C * m := by
    calc B / W ≤ B / (lam * (m : ℝ) ^ 2) := div_le_div_of_nonneg_left hB0 (by positivity) hWlow
      _ ≤ C / m * Φ + C * m := by
        rw [div_le_iff₀ (by positivity)]
        have e : (C / m * Φ + C * m) * (lam * (m : ℝ) ^ 2) =
            C * lam * m * Φ + C * lam * (m : ℝ) ^ 3 := by
          field_simp
        rw [e, hBdef]
        have j1 : 17 * K * m * Φ ≤ C * lam * m * Φ := by
          have : 0 ≤ (m : ℝ) * Φ := by positivity
          nlinarith
        have j2 : (16 * K + 15) * (m : ℝ) ^ 3 ≤ C * lam * (m : ℝ) ^ 3 := by
          have : 0 ≤ (m : ℝ) ^ 3 := by positivity
          nlinarith
        linarith
  refine ⟨hne, ?_⟩
  by_cases hsing : ∃ g ∈ G.single w U A Ax T, G.Phi w U (G.drop A g) Ax T ≤ Φ
  · exact Or.inl hsing
  · right
    push Not at hsing
    have hS0 : 0 ≤ ∑ g ∈ G.single w U A Ax T,
        (T - G.deg w A g) * (G.Phi w U (G.drop A g) Ax T - Φ) := by
      refine sum_nonneg fun g hg => mul_nonneg ?_ (by linarith [hsing g hg])
      have := (mem_filter.1 hg).2.2.2; linarith
    have hsum : ∑ e ∈ A, w e * (G.Phi w U (G.kill A e) (G.cut Ax e) T' - Φ) ≤
        ∑ e ∈ A, w e * (B / W) := by
      rw [← sum_mul, show (∑ i ∈ A, w i) = W from rfl, mul_div_cancel₀ _ hWpos.ne']
      linarith
    obtain ⟨e, he, hle⟩ := exists_le_of_sum_le hne hsum
    refine ⟨e, he, ?_⟩
    have := le_of_mul_le_mul_left hle (hw e he).1
    have e2 : (1 + C / m) * Φ + C * m = Φ + (C / m * Φ + C * m) := by ring
    rw [e2]; linarith

/-- Potential bound after `j` real moves. -/
noncomputable def Bseq (Φ0 C : ℝ) (m : ℕ) : ℕ → ℝ
  | 0 => Φ0
  | j + 1 => (1 + C / m) * Bseq Φ0 C m j + C * m

/-- The state invariant of the packing run. -/
structure Inv (G : Lin α V) (M0 : Finset α) (Ax0 : Finset V) (m : ℕ)
    (A : Finset α) (Ax : Finset V) (P : Finset α) (s : ℕ) : Prop where
  sub : A ⊆ M0
  axsub : Ax ⊆ Ax0
  axes : ∀ f ∈ A, G.lab f 0 ∈ Ax ∧ G.lab f 1 ∈ Ax
  rows : #(Ax.filter (fun v => G.kind v = 0)) = s
  cols : #(Ax.filter (fun v => G.kind v = 1)) = s
  psub : P ⊆ M0
  pcard : #P + s = m
  pdisj : ∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (G.labs p) (G.labs q)
  pa : ∀ p ∈ P, ∀ f ∈ A, Disjoint (G.labs p) (G.labs f)

theorem filter_kind_labs {f : α} {k : Fin 4} (Ax : Finset V) (hf : G.lab f k ∈ Ax) :
    (Ax.filter (fun v => G.kind v = k)).filter (fun v => v ∈ G.labs f) = {G.lab f k} := by
  ext v
  simp only [mem_filter, mem_singleton]
  constructor
  · rintro ⟨⟨_, hk⟩, hv⟩
    obtain ⟨j, rfl⟩ := mem_labs.1 hv
    rw [G.kind_lab] at hk; rw [hk]
  · rintro rfl; exact ⟨⟨hf, G.kind_lab _ _⟩, lab_mem _ _⟩

theorem filter_kind_cut {e : α} {k : Fin 4} (Ax : Finset V) :
    (G.cut Ax e).filter (fun v => G.kind v = k) =
      (Ax.filter (fun v => G.kind v = k)).erase (G.lab e k) := by
  ext v
  simp only [cut, mem_filter, mem_erase]
  constructor
  · rintro ⟨⟨hv, hve⟩, hk⟩
    exact ⟨fun h => hve (h ▸ lab_mem e k), hv, hk⟩
  · rintro ⟨hne, hv, hk⟩
    refine ⟨⟨hv, fun hve => hne ?_⟩, hk⟩
    obtain ⟨j, rfl⟩ := mem_labs.1 hve
    rw [G.kind_lab] at hk; rw [hk]

theorem deg_le_count (M0 A : Finset α) (hA : A ⊆ M0) (m : ℕ)
    (hw : ∀ f ∈ M0, 0 < w f ∧ w f ≤ 1)
    (hcnt : ∀ v, #(M0.filter (fun f => v ∈ G.labs f)) ≤ m) (v : V) : G.deg w A v ≤ m := by
  unfold deg
  calc ∑ f ∈ A.filter (fun f => v ∈ G.labs f), w f
      ≤ ∑ _f ∈ A.filter (fun f => v ∈ G.labs f), (1 : ℝ) :=
        sum_le_sum fun f hf => (hw f (hA (mem_filter.1 hf).1)).2
    _ = #(A.filter (fun f => v ∈ G.labs f)) := by simp
    _ ≤ m := by
        have := (card_le_card (filter_subset_filter (fun f => v ∈ G.labs f) hA)).trans (hcnt v)
        exact_mod_cast this

/-- **Monotone packing.** A run of moves ends with fewer than `η m` unmatched rows,
using pairwise label-disjoint cells of `M0`. -/
theorem pack (U : Finset V) (M0 : Finset α) (Ax0 : Finset V) (m : ℕ) (a η κ lam K C : ℝ)
    (hU : ∀ f ∈ M0, G.labs f ⊆ U) (hw : ∀ f ∈ M0, 0 < w f ∧ w f ≤ 1)
    (hcnt : ∀ v, #(M0.filter (fun f => v ∈ G.labs f)) ≤ m)
    (hAx0U : Ax0 ⊆ U) (hAx0k : ∀ v ∈ Ax0, G.kind v = 0 ∨ G.kind v = 1)
    (hrow0 : #(Ax0.filter (fun v => G.kind v = 0)) = m)
    (hcol0 : #(Ax0.filter (fun v => G.kind v = 1)) = m)
    (hAx0 : ∀ f ∈ M0, G.lab f 0 ∈ Ax0 ∧ G.lab f 1 ∈ Ax0)
    (ha : 0 ≤ a) (ham : a * (m : ℝ) ^ 2 ≤ 1)
    (hκ0 : 0 < κ) (hK : 2 + 2 / κ ≤ K) (hlam : 0 < lam)
    (hC1 : 17 * K ≤ C * lam) (hC2 : 16 * K + 15 ≤ C * lam)
    (hη : ∀ s : ℕ, η * m ≤ s → s ≤ m →
      1 ≤ s ∧ κ * m ≤ a * ((s : ℝ) - 1) ^ 3 ∧ 2 * lam * (m : ℝ) ^ 2 ≤ a * (s : ℝ) ^ 4)
    (hB : ∀ j ≤ m, Bseq (G.Phi w U M0 Ax0 (a * (m : ℝ) ^ 3)) C m j ≤ lam ^ 2 * (m : ℝ) ^ 3) :
    ∃ P ⊆ M0, (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (G.labs p) (G.labs q)) ∧
      (m : ℝ) - #P < η * m := by
  set Φ0 := G.Phi w U M0 Ax0 (a * (m : ℝ) ^ 3)
  have hC0 : 0 ≤ C := by
    have : 0 < C * lam := by
      have : 0 ≤ K := le_trans (by positivity) hK
      linarith
    exact (pos_of_mul_pos_left this hlam.le).le
  have step : ∀ (A : Finset α) (Ax : Finset V) (P : Finset α) (s : ℕ),
      Inv G M0 Ax0 m A Ax P s → G.Phi w U A Ax (a * (s : ℝ) ^ 3) ≤ Bseq Φ0 C m (m - s) →
      η * m ≤ s → ∃ (A' : Finset α) (Ax' : Finset V) (P' : Finset α) (s' : ℕ), #A' < #A ∧
        Inv G M0 Ax0 m A' Ax' P' s' ∧
        G.Phi w U A' Ax' (a * (s' : ℝ) ^ 3) ≤ Bseq Φ0 C m (m - s') := by
    intro A Ax P s I hΦ hs
    have hsm : s ≤ m := by have := I.pcard; omega
    obtain ⟨hs1, hκs, hlams⟩ := hη s hs hsm
    have hwA : ∀ f ∈ A, 0 < w f ∧ w f ≤ 1 := fun f hf => hw f (I.sub hf)
    have hAxk : ∀ v ∈ Ax, G.kind v = 0 ∨ G.kind v = 1 := fun v hv => hAx0k v (I.axsub hv)
    have hAxc : #Ax ≤ 2 * m := by
      have hsub : Ax ⊆ Ax.filter (fun v => G.kind v = 0) ∪ Ax.filter (fun v => G.kind v = 1) := by
        intro v hv; rcases hAxk v hv with h | h <;> simp [hv, h]
      have := (card_le_card hsub).trans (card_union_le _ _)
      rw [I.rows, I.cols] at this; omega
    have hBj : Bseq Φ0 C m (m - s) ≤ lam ^ 2 * (m : ℝ) ^ 3 := hB _ (Nat.sub_le _ _)
    obtain ⟨hne, hmove⟩ := good_move U A Ax (Ax.filter (fun v => G.kind v = 0)) a s m κ lam K C
      (fun f hf => hU f (I.sub hf)) hwA I.axes ((I.axsub).trans hAx0U) (filter_subset _ _) I.rows
      (fun f hf => by rw [filter_kind_labs Ax (I.axes f hf).1, card_singleton]) hAxc
      (deg_le_count M0 A I.sub m hw hcnt) ha ham hs1 hsm hκ0 hκs hK hlam hlams hC1 hC2
      (hΦ.trans hBj)
    rcases hmove with ⟨g, hg, hgΦ⟩ | ⟨e, he, heΦ⟩
    · -- singleton move
      refine ⟨G.drop A g, Ax, P, s, ?_, ?_, hgΦ.trans hΦ⟩
      · refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
        have hpos := (mem_filter.1 hg).2.2.1
        obtain ⟨f, hf⟩ : ∃ f ∈ A, g ∈ G.labs f := by
          by_contra hno
          push Not at hno
          have : G.deg w A g = 0 := sum_eq_zero fun f hf =>
            absurd (mem_filter.1 hf).2 (hno f (mem_filter.1 hf).1)
          linarith
        exact (mem_filter.1 (hsub hf.1)).2 hf.2
      · exact ⟨(filter_subset _ _).trans I.sub, I.axsub,
          fun f hf => I.axes f (filter_subset _ _ hf), I.rows, I.cols, I.psub, I.pcard, I.pdisj,
          fun p hp f hf => I.pa p hp f (filter_subset _ _ hf)⟩
    · -- real move
      have heP : e ∉ P := fun hp => by
        have := I.pa e hp e he
        obtain ⟨v, hv⟩ := labs_nonempty (G := G) e
        exact disjoint_left.1 this hv hv
      refine ⟨G.kill A e, G.cut Ax e, insert e P, s - 1, ?_, ?_, ?_⟩
      · refine card_lt_card ⟨filter_subset _ _, fun hsub => ?_⟩
        have := (mem_filter.1 (hsub he)).2
        obtain ⟨v, hv⟩ := labs_nonempty (G := G) e
        exact disjoint_left.1 this hv hv
      · refine ⟨(filter_subset _ _).trans I.sub, (filter_subset _ _).trans I.axsub, ?_, ?_, ?_,
          insert_subset (I.sub he) I.psub, ?_, ?_, ?_⟩
        · intro f hf
          have hd := (mem_filter.1 hf).2
          obtain ⟨h0, h1⟩ := I.axes f (mem_filter.1 hf).1
          exact ⟨mem_filter.2 ⟨h0, fun h => disjoint_left.1 hd (lab_mem f 0) h⟩,
            mem_filter.2 ⟨h1, fun h => disjoint_left.1 hd (lab_mem f 1) h⟩⟩
        · rw [filter_kind_cut, card_erase_of_mem (mem_filter.2 ⟨(I.axes e he).1, G.kind_lab _ _⟩),
            I.rows]
        · rw [filter_kind_cut, card_erase_of_mem (mem_filter.2 ⟨(I.axes e he).2, G.kind_lab _ _⟩),
            I.cols]
        · rw [card_insert_of_notMem heP]; have := I.pcard; omega
        · intro p hp q hq hpq
          rw [mem_insert] at hp hq
          rcases hp with rfl | hp <;> rcases hq with rfl | hq
          · exact absurd rfl hpq
          · exact (I.pa q hq p he).symm
          · exact I.pa p hp q he
          · exact I.pdisj p hp q hq hpq
        · intro p hp f hf
          rw [mem_insert] at hp
          rcases hp with rfl | hp
          · exact (mem_filter.1 hf).2.symm
          · exact I.pa p hp f (filter_subset _ _ hf)
      · have hcast : ((s - 1 : ℕ) : ℝ) = (s : ℝ) - 1 := by
          rw [Nat.cast_sub hs1, Nat.cast_one]
        rw [hcast, show m - (s - 1) = (m - s) + 1 by omega, Bseq]
        refine heΦ.trans (add_le_add (mul_le_mul_of_nonneg_left hΦ (by positivity)) le_rfl)
  have key : ∀ n : ℕ, ∀ (A : Finset α) (Ax : Finset V) (P : Finset α) (s : ℕ), #A ≤ n →
      Inv G M0 Ax0 m A Ax P s → G.Phi w U A Ax (a * (s : ℝ) ^ 3) ≤ Bseq Φ0 C m (m - s) →
      ∃ P ⊆ M0, (∀ p ∈ P, ∀ q ∈ P, p ≠ q → Disjoint (G.labs p) (G.labs q)) ∧
        (m : ℝ) - #P < η * m := by
    intro n
    induction n with
    | zero =>
      intro A Ax P s hn I hΦ
      by_cases hs : (s : ℝ) < η * m
      · refine ⟨P, I.psub, I.pdisj, ?_⟩
        have : (#P : ℝ) + s = m := by exact_mod_cast I.pcard
        linarith
      · obtain ⟨A', _, _, _, hlt, _⟩ := step A Ax P s I hΦ (not_lt.1 hs)
        omega
    | succ n ih =>
      intro A Ax P s hn I hΦ
      by_cases hs : (s : ℝ) < η * m
      · refine ⟨P, I.psub, I.pdisj, ?_⟩
        have : (#P : ℝ) + s = m := by exact_mod_cast I.pcard
        linarith
      · obtain ⟨A', Ax', P', s', hlt, I', hΦ'⟩ := step A Ax P s I hΦ (not_lt.1 hs)
        exact ih A' Ax' P' s' (by omega) I' hΦ'
  exact key #M0 M0 Ax0 ∅ m le_rfl
    ⟨subset_refl _, subset_refl _, hAx0, hrow0, hcol0, empty_subset _, by simp,
      by simp, by simp⟩ (by simp [Bseq, Φ0])

end Lin

end Queens.Rounding
