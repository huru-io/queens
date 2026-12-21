/-
Final assembly: every legal placement of at most `0.10168 n` queens on the `n × n`
board extends to a full solution, for all large `n`.

The fractional half (`SparseRefundBoard.lean`, outside this directory) gives weights on the
free cells; `Board.lean` turns them into the inputs of the frame rounding theorem
(`Round.lean`). This file fixes the constants and checks every numerical side condition.
-/
import Queens.Bounds.Rounding.Board

open Finset Real

namespace Queens.Rounding.Final

/-! ### Constants -/

/-- Diagonal slack, as a share of the row level. -/
noncomputable def p : ℝ := 1 / 157612032
noncomputable def η : ℝ := p ^ 2 / 1000
noncomputable def κ : ℝ := η ^ 3 / 160
noncomputable def lam : ℝ := η ^ 4 / 40
noncomputable def K : ℝ := 2 + 2 / κ
noncomputable def C : ℝ := (17 * K + 15) / lam
noncomputable def x : ℝ := p ^ 4 / 1000
noncomputable def y : ℝ := lam ^ 2 / (8 * exp C)
noncomputable def z : ℝ := 2 * x
noncomputable def β : ℝ := p ^ 4 / 100
noncomputable def δ0 : ℝ := 3 / 4 * p ^ 2 - 2 * x
noncomputable def δ : ℝ := δ0 - 8 * η
noncomputable def θ : ℝ := (δ * (δ - η) - (z + β)) / (p ^ 2 * (δ - η))

theorem p_pos : 0 < p := by norm_num [p]
theorem p_le : p ≤ 1 := by norm_num [p]
theorem p_sq : 1 / 2 ≤ (1 - p) ^ 2 := by norm_num [p]
theorem p_sq_le : (1 - p) ^ 2 ≤ 1 := by norm_num [p]
theorem η_pos : 0 < η := by unfold η; have := p_pos; positivity
theorem κ_pos : 0 < κ := by unfold κ; have := η_pos; positivity
theorem lam_pos : 0 < lam := by unfold lam; have := η_pos; positivity
theorem K_pos : 0 < K := by unfold K; have := κ_pos; positivity
theorem C_pos : 0 < C := by unfold C; have := K_pos; have := lam_pos; positivity
theorem x_pos : 0 < x := by unfold x; have := p_pos; positivity
theorem y_pos : 0 < y := by unfold y; have := lam_pos; positivity
theorem β_pos : 0 < β := by unfold β; have := p_pos; positivity
theorem Cl : C * lam = 17 * K + 15 := by unfold C; field_simp [lam_pos.ne']
theorem phi : 0 < δ - η := by norm_num [δ, δ0, η, x, p]
theorem win : 2 / 5 < 2 * (θ - η) - 1 := by norm_num [θ, δ, δ0, η, x, z, β, p]
theorem hθ : θ * (p ^ 2 * (δ - η)) = δ * (δ - η) - (z + β) := by
  unfold θ; have := phi; have := p_pos; field_simp

/-! ### The error term `ε ≈ 2 m^{3/4}` -/

/-- `2 (q + 1)^3` with `q = ⌊m^{1/4}⌋`. -/
def eps (m : ℕ) : ℕ := 2 * (Nat.sqrt (Nat.sqrt m) + 1) ^ 3

theorem eps_four (m : ℕ) : 16 * m ^ 3 ≤ eps m ^ 4 := by
  have h1 : m < (Nat.sqrt m + 1) ^ 2 := Nat.lt_succ_sqrt' m
  have h2 : Nat.sqrt m + 1 ≤ (Nat.sqrt (Nat.sqrt m) + 1) ^ 2 := Nat.lt_succ_sqrt' _
  have h3 : m ≤ (Nat.sqrt (Nat.sqrt m) + 1) ^ 4 := by
    calc m ≤ (Nat.sqrt m + 1) ^ 2 := h1.le
      _ ≤ ((Nat.sqrt (Nat.sqrt m) + 1) ^ 2) ^ 2 := Nat.pow_le_pow_left h2 2
      _ = _ := by ring
  have h4 := Nat.pow_le_pow_left h3 3
  unfold eps
  calc 16 * m ^ 3 ≤ 16 * ((Nat.sqrt (Nat.sqrt m) + 1) ^ 4) ^ 3 := Nat.mul_le_mul_left 16 h4
    _ = _ := by ring

theorem eps_small (m : ℕ) (hq : 1 ≤ Nat.sqrt (Nat.sqrt m)) :
    eps m * Nat.sqrt (Nat.sqrt m) ≤ 16 * m := by
  set q := Nat.sqrt (Nat.sqrt m)
  have h1 : q * q ≤ Nat.sqrt m := Nat.sqrt_le _
  have h2 : Nat.sqrt m * Nat.sqrt m ≤ m := Nat.sqrt_le _
  have h4 : q ^ 4 ≤ m := by
    calc q ^ 4 = (q * q) * (q * q) := by ring
      _ ≤ Nat.sqrt m * Nat.sqrt m := Nat.mul_le_mul h1 h1
      _ ≤ m := h2
  unfold eps
  calc 2 * (q + 1) ^ 3 * q ≤ 2 * (2 * q) ^ 3 * q := by
        gcongr; omega
    _ = 16 * q ^ 4 := by ring
    _ ≤ 16 * m := Nat.mul_le_mul_left 16 h4

theorem le_quart {m Q : ℕ} (h : Q ^ 4 ≤ m) : Q ≤ Nat.sqrt (Nat.sqrt m) := by
  rw [Nat.le_sqrt, Nat.le_sqrt]
  calc Q * Q * (Q * Q) = Q ^ 4 := by ring
    _ ≤ m := h

/-! ### Thresholds -/

noncomputable def Q : ℕ := ⌈16 / min x y⌉₊ + 1

/-- Size of the free side from which every condition holds. -/
noncomputable def Nm : ℕ :=
  2000000000 + ⌈2 / η⌉₊ + Q ^ 4 + ⌈2 * exp C * (64 + C) / lam ^ 2⌉₊ +
    (⌈15 / ((2 * (θ - η) - 1) * β ^ 2)⌉₊ + 1)

theorem ceil_le {r : ℝ} {m : ℕ} (h : ⌈r⌉₊ ≤ m) : r ≤ m :=
  (Nat.le_ceil r).trans (by exact_mod_cast h)

open Queens.SparseRefundBoard

/-- **Every legal placement of at most `0.10168 n` queens extends to a full solution,
for all large `n`.** The placement is `b.pins`; the full solution is the placement together
with one queen on each free row, at the free column given by `Q`, on an unattacked cell, no
two of them sharing a row, column or diagonal. -/
theorem extends_10168 : ∃ N : ℕ, ∀ b : Instance, 100000 * b.pins.length ≤ 10168 * b.n →
    N ≤ b.n → ∃ Q : Finset (Fin b.m × Fin b.m), #Q = b.m ∧
      (∀ e ∈ Q, Queens.SparseOrderDelete.Legal b.pins (b.r e.1) (b.c e.2)) ∧
      b.frame.Rainbow Q := by
  refine ⟨2 * Nm, fun b density hn => ?_⟩
  have hmN : Nm ≤ b.m := by
    have := b.small; unfold Instance.m at *; omega
  have hsize : 2000000000 ≤ b.m := by unfold Nm at hmN; omega
  have hηm : 2 / η ≤ (b.m : ℝ) := ceil_le (by unfold Nm at hmN; omega)
  have hQm : Q ^ 4 ≤ b.m := by unfold Nm at hmN; omega
  have hexpm : 2 * exp C * (64 + C) / lam ^ 2 ≤ (b.m : ℝ) := ceil_le (by unfold Nm at hmN; omega)
  have hwinm : 15 / ((2 * (θ - η) - 1) * β ^ 2) < (b.m : ℝ) := by
    have h : ⌈15 / ((2 * (θ - η) - 1) * β ^ 2)⌉₊ + 1 ≤ b.m := by unfold Nm at hmN; omega
    have := Nat.le_ceil (15 / ((2 * (θ - η) - 1) * β ^ 2))
    have h' : ((⌈15 / ((2 * (θ - η) - 1) * β ^ 2)⌉₊ : ℕ) : ℝ) + 1 ≤ b.m := by exact_mod_cast h
    linarith
  set M : ℝ := (b.m : ℝ) with hMdef
  have hM0 : 0 < M := by rw [hMdef]; exact_mod_cast (by omega : 0 < b.m)
  -- the row level `T`
  have hT0 := b.T_nonneg (by omega)
  have hTle := b.T_le
  have hTge : M / 10 ≤ b.T := by
    refine le_trans ?_ b.T_ge
    have hZ : 2 * 6567168 * (b.m : ℤ) ≤ 10 * (A b.m - 64 * 6567168) := by
      have := Queens.SparseRefundBoard.padding b.m
      unfold A Queens.SparseRefundBoard.k at *; omega
    have hR : ((2 * 6567168 * (b.m : ℤ) : ℤ) : ℝ) ≤ ((10 * (A b.m - 64 * 6567168) : ℤ) : ℝ) := by
      exact_mod_cast hZ
    push_cast at hR
    rw [le_div_iff₀ (by norm_num)]; push_cast; rw [hMdef]; linarith
  set D := (1 - p) ^ 2 * b.T with hDdef
  have hD : M / 20 ≤ D := by
    calc M / 20 = 1 / 2 * (M / 10) := by ring
      _ ≤ D := mul_le_mul p_sq hTge (by positivity) (by positivity)
  have hD0 : D ≤ M := (mul_le_of_le_one_left hT0 p_sq_le).trans hTle
  -- the error term
  set ε : ℝ := (eps b.m : ℝ) with hεdef
  have hε0 : 0 ≤ ε := by positivity
  have hε4 : 16 * M ^ 3 ≤ ε ^ 4 := by
    rw [hMdef, hεdef]; exact_mod_cast eps_four b.m
  have hqQ : Q ≤ Nat.sqrt (Nat.sqrt b.m) := le_quart hQm
  set q := Nat.sqrt (Nat.sqrt b.m) with hqdef
  have hq1 : 1 ≤ q := le_trans (by unfold Q; omega) hqQ
  have hq0 : (0 : ℝ) < q := by exact_mod_cast hq1
  have hεq : ε * q ≤ 16 * M := by
    rw [hεdef, hMdef]; exact_mod_cast eps_small b.m hq1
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
  -- the diagonals
  have hgap : b.T - (((b.m : ℤ) / 5 : ℤ) : ℝ) / (2 * 6567168) ≤ D := by
    have hg5 : (b.m : ℤ) - 4 ≤ 5 * ((b.m : ℤ) / 5) := by omega
    have hg : (M - 4) / 5 ≤ (((b.m : ℤ) / 5 : ℤ) : ℝ) := by
      have : (((b.m : ℤ) - 4 : ℤ) : ℝ) ≤ ((5 * ((b.m : ℤ) / 5) : ℤ) : ℝ) := by exact_mod_cast hg5
      push_cast at this; rw [hMdef]; linarith
    have hsz : (2000000000 : ℝ) ≤ M := by rw [hMdef]; exact_mod_cast hsize
    have h1 : D = b.T - (2 * p - p ^ 2) * b.T := by rw [hDdef]; ring
    have h2 : (2 * p - p ^ 2) * b.T ≤ 2 * p * M := by
      have := p_pos
      nlinarith [mul_nonneg (sq_nonneg p) hT0, mul_le_mul_of_nonneg_left hTle (by positivity : (0 : ℝ) ≤ 2 * p)]
    have h3 : 2 * p * M ≤ (((b.m : ℤ) / 5 : ℤ) : ℝ) / (2 * 6567168) := by
      rw [le_div_iff₀ (by norm_num)]; unfold p; linarith
    linarith
  have hsm : ∀ d, ∑ e ∈ b.E.filter (fun e => b.frame.sm e = d), b.wt e ≤ D :=
    fun d => (b.diag_band density hsize true d).trans hgap
  have hdf : ∀ d, ∑ e ∈ b.E.filter (fun e => b.frame.df e = d), b.wt e ≤ D :=
    fun d => (b.diag_band density hsize false d).trans hgap
  -- the sizes `s ≥ η m`
  have hηs : ∀ s : ℕ, η * M ≤ s → s ≤ b.m → 1 ≤ s ∧
      κ * M ≤ D / M ^ 3 * ((s : ℝ) - 1) ^ 3 ∧ 2 * lam * M ^ 2 ≤ D / M ^ 3 * (s : ℝ) ^ 4 := by
    intro s hs _
    have hηM : 2 ≤ η * M := by
      have := (div_le_iff₀ η_pos).1 hηm; linarith
    have hDm : M / 20 / M ^ 3 ≤ D / M ^ 3 := div_le_div_of_nonneg_right hD (by positivity)
    have hs1 : η * M / 2 ≤ (s : ℝ) - 1 := by linarith
    have hD0' : 0 ≤ D := le_trans (by positivity) hD
    have hη0 := η_pos
    refine ⟨by exact_mod_cast (by linarith : (1 : ℝ) ≤ s), ?_, ?_⟩
    · calc κ * M = M / 20 / M ^ 3 * (η * M / 2) ^ 3 := by
            unfold κ; field_simp; ring
        _ ≤ D / M ^ 3 * ((s : ℝ) - 1) ^ 3 :=
            mul_le_mul hDm (pow_le_pow_left₀ (by positivity) hs1 3) (by positivity) (by positivity)
    · calc 2 * lam * M ^ 2 = M / 20 / M ^ 3 * (η * M) ^ 4 := by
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
  have hδ0 : δ0 * M ≤ p ^ 2 * ((1 / 2 + 1 / 4) * M) - 2 * ε := by unfold δ0; linarith
  have hz : 2 * (ε * M) ≤ z * M ^ 2 := by
    have := mul_le_mul_of_nonneg_right hεx hM0.le; unfold z; nlinarith
  have hwin : 15 < (2 * (θ - η) - 1) * β ^ 2 * M := by
    have hc : 0 < (2 * (θ - η) - 1) * β ^ 2 := by have := win; have := β_pos; positivity
    have := (div_lt_iff₀ hc).1 hwinm; linarith
  obtain ⟨Q, hR, hc, hsub⟩ := b.frame.round b.E b.wt (fun e _ => b.wt_mem e) (by omega)
    (T := b.T) (p := p) (ε := ε) (ℓ := 32) (γ := 1 / 4) hT0 p_pos p_le hε0 hε4 hD0
    (fun i => le_of_eq_of_le (by ring) (b.E_row i)) (fun j => le_of_eq_of_le (by ring) (b.E_col j))
    (fun i => abs_le.2 ⟨by linarith [(b.row_band i).1], by linarith [(b.row_band i).2]⟩)
    (fun j => abs_le.2 ⟨by linarith [(b.col_band j).1], by linarith [(b.col_band j).2]⟩)
    hsm hdf (η := η) (κ := κ) (lam := lam) (K := K) (C := C) κ_pos le_rfl lam_pos
    (by rw [Cl]; linarith) (by rw [Cl]; linarith [K_pos]) hηs hexp
    (δ0 := δ0) (δ := δ) (z := z) (β := β) (θ := θ) β_pos.le
    (by have := β_pos; unfold z; have := x_pos; positivity) hδ0 hz le_rfl phi hθ.le hwin
  exact ⟨Q, hc, fun e he => (mem_filter.1 (hsub he)).2, hR⟩

open Queens.SparseOrderDelete (Pin onBoard independent rows cols Legal) in
/-- The same statement with the placement given directly: `pins` are nonattacking queens on
the `n × n` board, at most `0.10168 n` of them. Then there are `n - #pins` further queens,
one on each free row (`rows n pins i`) and each free column (`cols n pins j`), on cells no
pin attacks, and no two of them share a row, column or diagonal. -/
theorem every_placement_extends : ∃ N : ℕ, ∀ (n : ℕ) (pins : List Pin), onBoard n pins →
    independent pins → 100000 * pins.length ≤ 10168 * n → N ≤ n →
    ∃ Q : Finset (Fin (n - pins.length) × Fin (n - pins.length)), #Q = n - pins.length ∧
      (∀ e ∈ Q, Legal pins (rows n pins e.1) (cols n pins e.2)) ∧
      ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧
        rows n pins e.1 + cols n pins e.2 ≠ rows n pins f.1 + cols n pins f.2 ∧
        rows n pins e.1 - cols n pins e.2 ≠ rows n pins f.1 - cols n pins f.2 := by
  obtain ⟨N, hN⟩ := extends_10168
  refine ⟨N + 1, fun n pins ok safe density hn => ?_⟩
  let b : Instance := ⟨n, pins, ok, safe, by omega⟩
  obtain ⟨Q, hc, hL, hR⟩ := hN b density (by show N ≤ n; omega)
  refine ⟨Q, hc, hL, fun e he f hf hef => ?_⟩
  obtain ⟨h1, h2, h3⟩ := hR he hf hef
  exact ⟨h1, h2, fun h => h3 (Or.inl h), fun h => h3 (Or.inr h)⟩

end Queens.Rounding.Final
