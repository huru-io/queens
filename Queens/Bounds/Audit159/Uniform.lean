import Queens.Bounds.Rounding.Final

/-! Parametric version of the numerical assembly in Rounding/Final.lean.
The plan only uses allowed cells. No support condition on allowed cells with
weight zero is needed, since augmentation may use those cells. -/
namespace Queens.Audit159

open Finset Real Rounding
open Rounding.Final (eps eps_four eps_small le_quart ceil_le)

structure Plan {m : ℕ} (F : Frame m) (E : Finset (Cell m)) (σ U : ℝ) where
  w : Cell m → ℝ
  peak : ∀ e ∈ E, 0 ≤ w e ∧ w e ≤ U / m
  row : ∀ i, ∑ e ∈ E.filter (fun e => e.1 = i), w e = 1
  col : ∀ j, ∑ e ∈ E.filter (fun e => e.2 = j), w e = 1
  sm : ∀ d, ∑ e ∈ E.filter (fun e => F.sm e = d), w e ≤ 1 - σ
  df : ∀ d, ∑ e ∈ E.filter (fun e => F.df e = d), w e ≤ 1 - σ

set_option maxHeartbeats 3500000 in
theorem uniform (γ σ U : ℝ) (hγ : 0 < γ) (hs : 0 < σ) :
    ∃ N : ℕ, ∀ (m : ℕ) (F : Frame m) (E : Finset (Cell m)), N ≤ m →
      (∀ i, (1 / 2 + γ) * m ≤ (#(E.filter (fun e => e.1 = i)) : ℝ)) →
      (∀ j, (1 / 2 + γ) * m ≤ (#(E.filter (fun e => e.2 = j)) : ℝ)) →
      Plan F E σ U → ∃ Q : Finset (Cell m), F.Rainbow Q ∧ #Q = m ∧ Q ⊆ E := by
  let p := min (1/4 : ℝ) (σ / 2)
  let V := max 1 U
  have hV1 : 1 ≤ V := le_max_left _ _
  have hV : 0 < V := by linarith
  have p_pos : 0 < p := lt_min (by norm_num) (by positivity)
  have p_quart : p ≤ 1/4 := min_le_left _ _
  have p_le : p ≤ 1 := by linarith
  have p_sq : 1 / 2 ≤ (1 - p) ^ 2 := by nlinarith [sq_nonneg p]
  have p_sq_le : (1 - p) ^ 2 ≤ 1 := by nlinarith
  have p_slack : 1 - σ ≤ (1 - p) ^ 2 := by
    have : p ≤ σ/2 := min_le_right _ _
    nlinarith [sq_nonneg p]
  let η := γ * p ^ 2 / 1000
  let κ := η ^ 3 / (16 * V)
  let lam := η ^ 4 / (4 * V)
  let K := 2 + 2 / κ
  let C := (17 * K + 15) / lam
  let x := γ * p ^ 4 / 1000
  let y := lam ^ 2 / (8 * exp C)
  let z := 2 * x
  let β := γ * p ^ 4 / 100
  let δ0 := (1/2 + γ) * p ^ 2 - 2 * x
  let δ := δ0 - 8 * η
  let θ := 1/2 + γ/2
  have η_pos : 0 < η := by unfold η; positivity
  have κ_pos : 0 < κ := by unfold κ; positivity
  have lam_pos : 0 < lam := by unfold lam; positivity
  have K_pos : 0 < K := by unfold K; positivity
  have x_pos : 0 < x := by unfold x; positivity
  have y_pos : 0 < y := by unfold y; positivity
  have β_pos : 0 < β := by unfold β; positivity
  have Cl : C * lam = 17 * K + 15 := by unfold C; field_simp
  have hgp : γ * p ^ 2 ≤ γ := mul_le_of_le_one_right hγ.le (by nlinarith)
  have hgp2 : 0 < γ * p ^ 2 := by positivity
  have hgp4 : γ * p ^ 4 ≤ γ * p ^ 2 := by
    have := mul_le_mul_of_nonneg_right hgp (sq_nonneg p)
    linarith
  have philo : p^2 / 2 ≤ δ - η := by unfold δ δ0 η x; linarith
  have phi : 0 < δ - η := lt_of_lt_of_le (by positivity) philo
  have win : 0 < 2 * (θ - η) - 1 := by unfold θ η; linarith
  have hθ : θ * (p ^ 2 * (δ - η)) ≤ δ * (δ - η) - (z + β) := by
    have up : γ * p^2 / 4 ≤ δ - θ * p^2 := by unfold θ δ δ0 x η; linarith
    have h := mul_le_mul up philo (by positivity) (by linarith)
    unfold z β x
    linarith [show 0 < γ * p^4 by positivity]
  let Q : ℕ := ⌈16 / min x y⌉₊ + 1
  let Nm : ℕ :=
    1 + ⌈2 / η⌉₊ + Q ^ 4 + ⌈2 * exp C * (64 + C) / lam ^ 2⌉₊ +
      (⌈15 / ((2 * (θ - η) - 1) * β ^ 2)⌉₊ + 1)
  refine ⟨Nm, ?_⟩
  intro m F E hmN hr hc a
  have hm : 0 < m := by unfold Nm at hmN; omega
  have hηm : 2 / η ≤ (m : ℝ) := ceil_le (by unfold Nm at hmN; omega)
  have hQm : Q ^ 4 ≤ m := by unfold Nm at hmN; omega
  have hexpm : 2 * exp C * (64 + C) / lam ^ 2 ≤ (m : ℝ) := ceil_le (by unfold Nm at hmN; omega)
  have hwinm : 15 / ((2 * (θ - η) - 1) * β ^ 2) < (m : ℝ) := by
    have h : ⌈15 / ((2 * (θ - η) - 1) * β ^ 2)⌉₊ + 1 ≤ m := by unfold Nm at hmN; omega
    have := Nat.le_ceil (15 / ((2 * (θ - η) - 1) * β ^ 2))
    have h' : ((⌈15 / ((2 * (θ - η) - 1) * β ^ 2)⌉₊ : ℕ) : ℝ) + 1 ≤ m := by exact_mod_cast h
    linarith
  set M : ℝ := (m : ℝ) with hMdef
  have hM0 : 0 < M := by rw [hMdef]; exact_mod_cast (by omega : 0 < m)
  let T := M / V
  let w := fun e => T * a.w e
  have hT0 : 0 ≤ T := by unfold T; positivity
  have hTle : T ≤ M := div_le_self hM0.le hV1
  have hw : ∀ e ∈ E, 0 ≤ w e ∧ w e ≤ 1 := by
    intro e he
    refine ⟨mul_nonneg hT0 (a.peak e he).1, ?_⟩
    calc w e ≤ T * (V / M) := mul_le_mul_of_nonneg_left
           ((a.peak e he).2.trans (div_le_div_of_nonneg_right (le_max_right _ _) hM0.le)) hT0
      _ = 1 := by unfold T; field_simp
  set D := (1 - p) ^ 2 * T with hDdef
  have hD : M / (2 * V) ≤ D := by
    calc M / (2 * V) = 1 / 2 * T := by unfold T; ring
      _ ≤ D := mul_le_mul_of_nonneg_right p_sq hT0
  have hD0 : D ≤ M := (mul_le_of_le_one_left hT0 p_sq_le).trans hTle
  have hd : ∀ (P : Cell m → Prop) [DecidablePred P],
      ∑ e ∈ E.filter P, a.w e ≤ 1 - σ → ∑ e ∈ E.filter P, w e ≤ D := by
    intro P _ h
    unfold w
    rw [← mul_sum, mul_comm]
    exact mul_le_mul_of_nonneg_right (h.trans p_slack) hT0
  -- the error term
  set ε : ℝ := (eps m : ℝ) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε4 : 16 * M ^ 3 ≤ ε ^ 4 := by
    rw [hMdef, hεdef]; exact_mod_cast eps_four m
  have hqQ : Q ≤ Nat.sqrt (Nat.sqrt m) := le_quart hQm
  set q := Nat.sqrt (Nat.sqrt m) with hqdef
  have hq1 : 1 ≤ q := le_trans (by unfold Q; omega) hqQ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hεq : ε * q ≤ 16 * M := by
    rw [hεdef, hMdef]; exact_mod_cast eps_small m hq1
  have hmin : 0 < min x y := lt_min x_pos y_pos
  have hQq : 16 ≤ min x y * q := by
    have h : 16 / min x y ≤ (q : ℝ) :=
      ceil_le (by unfold Q at hqQ; omega)
    rwa [div_le_iff₀ hmin, mul_comm] at h
  have hsmall : ∀ u, min x y ≤ u → ε ≤ u * M := by
    intro u hu
    have h1 : 16 ≤ u * q := hQq.trans (mul_le_mul_of_nonneg_right hu hq0.le)
    have h2 : 16 * M ≤ u * q * M := mul_le_mul_of_nonneg_right h1 hM0.le
    refine le_of_mul_le_mul_right ?_ hq0
    calc ε * q ≤ u * q * M := hεq.trans h2
      _ = u * M * q := by ring
  have hεx := hsmall x (min_le_left _ _)
  have hεy := hsmall y (min_le_right _ _)
  -- the sizes `s ≥ η m`
  have hηs : ∀ s : ℕ, η * M ≤ s → s ≤ m → 1 ≤ s ∧
      κ * M ≤ D / M ^ 3 * ((s : ℝ) - 1) ^ 3 ∧ 2 * lam * M ^ 2 ≤ D / M ^ 3 * (s : ℝ) ^ 4 := by
    intro s hs _
    have hηM : 2 ≤ η * M := by
      have := (div_le_iff₀ η_pos).1 hηm; linarith
    have hDm : M / (2 * V) / M ^ 3 ≤ D / M ^ 3 := div_le_div_of_nonneg_right hD (by positivity)
    have hs1 : η * M / 2 ≤ (s : ℝ) - 1 := by linarith
    have hD0' : 0 ≤ D := le_trans (by positivity) hD
    have hη0 := η_pos
    refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ s), ?_, ?_⟩
    · calc κ * M = M / (2 * V) / M ^ 3 * (η * M / 2) ^ 3 := by
            unfold κ; field_simp; ring
        _ ≤ D / M ^ 3 * ((s : ℝ) - 1) ^ 3 :=
            mul_le_mul hDm (pow_le_pow_left₀ (by positivity) hs1 3) (by positivity) (by positivity)
    · calc 2 * lam * M ^ 2 = M / (2 * V) / M ^ 3 * (η * M) ^ 4 := by
            unfold lam; field_simp; ring
        _ ≤ D / M ^ 3 * (s : ℝ) ^ 4 :=
            mul_le_mul hDm (pow_le_pow_left₀ (by positivity) hs 4) (by positivity) (by positivity)
  -- the exponential budget
  have hexp : exp C * (2 * M ^ 2 * (32 + 2 * ε) + C * M ^ 2) ≤ lam ^ 2 * M ^ 3 := by
    have e1 : 4 * ε * exp C ≤ lam ^ 2 * M / 2 := by
      calc 4 * ε * exp C ≤ 4 * (y * M) * exp C := by gcongr
        _ = lam ^ 2 * M / 2 := by unfold y; field_simp; ring
    have e2 : exp C * (64 + C) ≤ lam ^ 2 * M / 2 := by
      have := (div_le_iff₀ (by have := lam_pos; positivity)).1 hexpm
      linarith
    calc exp C * (2 * M ^ 2 * (32 + 2 * ε) + C * M ^ 2)
        = M ^ 2 * (exp C * (64 + C) + 4 * ε * exp C) := by ring
      _ ≤ M ^ 2 * (lam ^ 2 * M / 2 + lam ^ 2 * M / 2) :=
          mul_le_mul_of_nonneg_left (add_le_add e2 e1) (by positivity)
      _ = lam ^ 2 * M ^ 3 := by ring
  have hδ0 : δ0 * M ≤ p ^ 2 * ((1 / 2 + γ) * M) - 2 * ε := by unfold δ0; linarith
  have hz : 2 * (ε * M) ≤ z * M ^ 2 := by
    have := mul_le_mul_of_nonneg_right hεx hM0.le; unfold z; nlinarith
  have hwin : 15 < (2 * (θ - η) - 1) * β ^ 2 * M := by
    have hc : 0 < (2 * (θ - η) - 1) * β ^ 2 := by have := win; have := β_pos; positivity
    have := (div_lt_iff₀ hc).1 hwinm; linarith
  exact F.round E w hw hm
    (T := T) (p := p) (ε := ε) (ℓ := 32) (γ := γ) hT0 p_pos p_le hε0 hε4 hD0 hr hc
    (fun i => by unfold w; rw [← mul_sum, a.row]; norm_num)
    (fun j => by unfold w; rw [← mul_sum, a.col]; norm_num)
    (fun d => hd _ (a.sm d)) (fun d => hd _ (a.df d))
    (η := η) (κ := κ) (lam := lam) (K := K) (C := C) κ_pos le_rfl lam_pos
    (by rw [Cl]; linarith) (by rw [Cl]; linarith [K_pos]) hηs hexp
    (δ0 := δ0) (δ := δ) (z := z) (β := β) (θ := θ) β_pos.le
    (by unfold z; positivity) hδ0 hz le_rfl phi hθ hwin

#print axioms uniform
end Queens.Audit159
