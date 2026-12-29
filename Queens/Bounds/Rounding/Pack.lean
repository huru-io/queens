import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Order.Chebyshev
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FinCases

/-!
# Monotone packing: the one-step drift bound

The packing works on any family of cells that carry four labels of four kinds
(row, column, sum, difference) such that two labels determine a cell
("linear"). Cells have weights in `(0, 1]`. The potential adds, over a fixed
universe `U` of labels, the squared excess of each label's degree over the
target `T`: two-sided on live axes `Ax`, one-sided (positive part) elsewhere.

A *real move* picks a cell, deletes it with every cell sharing one of its
labels, and lowers the target by `h`. A *singleton move* deletes a non-axis
label of degree strictly between `0` and `T` with its cells. The main result
`drift` bounds the mass-weighted sum of potential changes over all moves
(mass `w e` for a real move, `T - deg g` for a singleton).
-/

namespace Queens.Rounding

open Finset

set_option linter.unusedSectionVars false

/-- A linear system: cells with four labels, one of each kind; two labels
determine a cell. -/
structure Lin (α V : Type*) where
  lab : α → Fin 4 → V
  kind : V → Fin 4
  kind_lab : ∀ e k, kind (lab e k) = k
  lin : ∀ e f k k', k ≠ k' → lab e k = lab f k → lab e k' = lab f k' → e = f

/-- Square of the error, two-sided on axes and one-sided elsewhere. -/
def ef (x : Prop) [Decidable x] (a : ℝ) : ℝ := if x then a else max a 0

theorem ef_mul (x : Prop) [Decidable x] (a : ℝ) : ef x a * a = (ef x a) ^ 2 := by
  unfold ef; split_ifs
  · ring
  · rcases le_total a 0 with h | h
    · rw [max_eq_right h]; ring
    · rw [max_eq_left h]; ring

theorem ef_zero (x : Prop) [Decidable x] {a : ℝ} (ha : a ≤ 0) (hx : ¬ x) : ef x a = 0 := by
  simp [ef, hx, max_eq_right ha]

theorem ef_step (x : Prop) [Decidable x] (a b : ℝ) :
    (ef x (a + b)) ^ 2 - (ef x a) ^ 2 ≤
      2 * ef x a * b + (if x ∨ 0 < a ∨ 0 < a + b then b ^ 2 else 0) := by
  unfold ef
  by_cases hx : x
  · simp only [hx, ite_true, true_or]; nlinarith
  · simp only [hx, ite_false, false_or]
    rcases le_total a 0 with ha | ha
    · rw [max_eq_right ha]
      rcases le_total (a + b) 0 with hb | hb
      · rw [max_eq_right hb]; split_ifs with hc
        · nlinarith
        · obtain ⟨h1, h2⟩ := not_or.1 hc; nlinarith [not_lt.1 h1, not_lt.1 h2]
      · rw [max_eq_left hb]; split_ifs with hc
        · nlinarith
        · obtain ⟨h1, h2⟩ := not_or.1 hc; nlinarith [not_lt.1 h1, not_lt.1 h2]
    · rw [max_eq_left ha]
      rcases le_total (a + b) 0 with hb | hb
      · rw [max_eq_right hb]; split_ifs with hc
        · nlinarith
        · obtain ⟨h1, h2⟩ := not_or.1 hc; nlinarith [not_lt.1 h1, not_lt.1 h2]
      · rw [max_eq_left hb]; split_ifs with hc
        · nlinarith
        · obtain ⟨h1, h2⟩ := not_or.1 hc; nlinarith [not_lt.1 h1, not_lt.1 h2]

theorem abs_ef_le (x : Prop) [Decidable x] (a : ℝ) : |ef x a| ≤ |a| := by
  unfold ef; split_ifs
  · exact le_rfl
  · rcases le_total a 0 with h | h
    · rw [max_eq_right h]; simp
    · rw [max_eq_left h]

namespace Lin

variable {α V : Type*} [DecidableEq α] [DecidableEq V] (G : Lin α V)

/-- The four labels of a cell. -/
def labs (e : α) : Finset V := univ.image (G.lab e)

variable {G}

theorem mem_labs {e : α} {v : V} : v ∈ G.labs e ↔ ∃ k, G.lab e k = v := by
  simp [labs]

theorem lab_mem (e : α) (k : Fin 4) : G.lab e k ∈ G.labs e := mem_labs.2 ⟨k, rfl⟩

theorem lab_inj (e : α) : Function.Injective (G.lab e) := fun k k' h => by
  have := congrArg G.kind h; simpa [G.kind_lab] using this

theorem card_labs (e : α) : #(G.labs e) = 4 := by
  rw [labs, card_image_of_injective _ (lab_inj e)]; simp

theorem labs_nonempty (e : α) : (G.labs e).Nonempty := ⟨_, lab_mem e 0⟩

theorem card_erase_labs {e : α} {v : V} (hv : v ∈ G.labs e) : #((G.labs e).erase v) = 3 := by
  rw [card_erase_of_mem hv, card_labs]

/-- Two distinct shared labels force equal cells. -/
theorem eq_of_two {e f : α} {u u' : V} (hu : u ≠ u') (hue : u ∈ G.labs e) (hu'e : u' ∈ G.labs e)
    (huf : u ∈ G.labs f) (hu'f : u' ∈ G.labs f) : e = f := by
  obtain ⟨k, rfl⟩ := mem_labs.1 hue
  obtain ⟨k', rfl⟩ := mem_labs.1 hu'e
  obtain ⟨j, hj⟩ := mem_labs.1 huf
  obtain ⟨j', hj'⟩ := mem_labs.1 hu'f
  have hjk : j = k := by have := congrArg G.kind hj; simpa [G.kind_lab] using this
  have hjk' : j' = k' := by have := congrArg G.kind hj'; simpa [G.kind_lab] using this
  subst hjk hjk'
  exact G.lin e f j j' (fun h => hu (by rw [h])) hj.symm hj'.symm

theorem card_pair_le (A : Finset α) {u u' : V} (hu : u ≠ u') :
    #(A.filter (fun f => u ∈ G.labs f ∧ u' ∈ G.labs f)) ≤ 1 := by
  refine card_le_one.2 fun e he f hf => ?_
  simp only [mem_filter] at he hf
  exact eq_of_two hu he.2.1 he.2.2 hf.2.1 hf.2.2

variable (G) (w : α → ℝ)

/-- Degree: surviving weight on a label. -/
def deg (A : Finset α) (v : V) : ℝ := ∑ f ∈ A.filter (fun f => v ∈ G.labs f), w f

/-- Total weight. -/
def mass (A : Finset α) : ℝ := ∑ f ∈ A, w f

/-- Error of a label: two-sided on live axes, positive part elsewhere. -/
def eps (A : Finset α) (Ax : Finset V) (T : ℝ) (v : V) : ℝ := ef (v ∈ Ax) (G.deg w A v - T)

/-- The potential. -/
def Phi (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) : ℝ :=
  ∑ v ∈ U, (G.eps w A Ax T v) ^ 2

/-- Total absolute error. -/
def Hs (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) : ℝ :=
  ∑ v ∈ U, |G.eps w A Ax T v|

/-- Real move: remove every cell sharing a label with `e`. -/
def kill (A : Finset α) (e : α) : Finset α := A.filter (fun f => Disjoint (G.labs f) (G.labs e))

/-- Real move on the live axes. -/
def cut (Ax : Finset V) (e : α) : Finset V := Ax.filter (fun v => v ∉ G.labs e)

/-- Singleton move: remove every cell on label `g`. -/
def drop (A : Finset α) (g : V) : Finset α := A.filter (fun f => g ∉ G.labs f)

/-- Candidate singleton labels. -/
noncomputable def single (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) : Finset V :=
  U.filter (fun g => g ∉ Ax ∧ 0 < G.deg w A g ∧ G.deg w A g < T)

/-- Degree lost at `v` by the real move at `e`. -/
def lossR (A : Finset α) (v : V) (e : α) : ℝ :=
  ∑ f ∈ A.filter (fun f => v ∈ G.labs f ∧ ¬ Disjoint (G.labs f) (G.labs e)), w f

/-- Degree lost at `v` by the singleton move at `g`. -/
def lossS (A : Finset α) (v g : V) : ℝ :=
  ∑ f ∈ A.filter (fun f => v ∈ G.labs f ∧ g ∈ G.labs f), w f

variable {G w}

theorem deg_kill (A : Finset α) (e : α) (v : V) :
    G.deg w (G.kill A e) v = G.deg w A v - G.lossR w A v e := by
  unfold deg kill lossR
  have h := sum_filter_add_sum_filter_not (A.filter (fun f => v ∈ G.labs f))
    (fun f => Disjoint (G.labs f) (G.labs e)) w
  rw [filter_filter, filter_filter] at h
  rw [filter_filter]
  have h2 : A.filter (fun f => Disjoint (G.labs f) (G.labs e) ∧ v ∈ G.labs f) =
      A.filter (fun f => v ∈ G.labs f ∧ Disjoint (G.labs f) (G.labs e)) :=
    filter_congr (fun _ _ => and_comm)
  rw [h2]; linarith

theorem deg_kill_self (A : Finset α) {e : α} {v : V} (hv : v ∈ G.labs e) :
    G.deg w (G.kill A e) v = 0 := by
  unfold deg kill
  rw [filter_filter, sum_eq_zero]
  intro f hf
  simp only [mem_filter] at hf
  exact absurd hv (disjoint_left.1 hf.2.1 hf.2.2)

theorem deg_drop (A : Finset α) (g v : V) :
    G.deg w (G.drop A g) v = G.deg w A v - G.lossS w A v g := by
  unfold deg drop lossS
  have h := sum_filter_add_sum_filter_not (A.filter (fun f => v ∈ G.labs f))
    (fun f => g ∉ G.labs f) w
  rw [filter_filter, filter_filter] at h
  rw [filter_filter]
  have h2 : A.filter (fun f => g ∉ G.labs f ∧ v ∈ G.labs f) =
      A.filter (fun f => v ∈ G.labs f ∧ g ∉ G.labs f) :=
    filter_congr (fun _ _ => and_comm)
  have h3 : A.filter (fun f => v ∈ G.labs f ∧ ¬ g ∉ G.labs f) =
      A.filter (fun f => v ∈ G.labs f ∧ g ∈ G.labs f) :=
    filter_congr (fun _ _ => by simp)
  rw [h2]; rw [h3] at h; linarith

theorem deg_drop_self (A : Finset α) (g : V) : G.deg w (G.drop A g) g = 0 := by
  unfold deg drop
  rw [filter_filter, sum_eq_zero]
  intro f hf
  simp only [mem_filter] at hf
  exact absurd hf.2.2 hf.2.1

theorem ef_congr {x y : Prop} [Decidable x] [Decidable y] (h : x ↔ y) (a : ℝ) :
    ef x a = ef y a := by
  unfold ef; split_ifs with h1 h2 h2 <;> first | rfl | (exfalso; tauto)

theorem ite_mono_prop {p q : Prop} [Decidable p] [Decidable q] (hpq : p → q) {c : ℝ}
    (hc : 0 ≤ c) : (if p then c else 0) ≤ (if q then c else 0) := by
  split_ifs <;> first | exact le_rfl | exact hc | (exfalso; tauto)

theorem lossR_nonneg (A : Finset α) (v : V) (e : α) (hw : ∀ f ∈ A, 0 ≤ w f) :
    0 ≤ G.lossR w A v e :=
  sum_nonneg fun f hf => hw f (mem_filter.1 hf).1

theorem lossS_nonneg (A : Finset α) (v g : V) (hw : ∀ f ∈ A, 0 ≤ w f) :
    0 ≤ G.lossS w A v g :=
  sum_nonneg fun f hf => hw f (mem_filter.1 hf).1

theorem deg_nonneg (A : Finset α) (v : V) (hw : ∀ f ∈ A, 0 ≤ w f) : 0 ≤ G.deg w A v :=
  sum_nonneg fun f hf => hw f (mem_filter.1 hf).1

/-- Change of the potential under a real move, label by label. -/
theorem step_real (U : Finset V) (A : Finset α) (Ax : Finset V) (T h : ℝ) (e : α)
    (hw : ∀ f ∈ A, 0 ≤ w f) (hh : 0 ≤ h) (hT : h ≤ T) :
    G.Phi w U (G.kill A e) (G.cut Ax e) (T - h) - G.Phi w U A Ax T ≤
      ∑ v ∈ U, (2 * G.eps w A Ax T v * (if v ∈ G.labs e then 0 else h - G.lossR w A v e)
        + (if v ∈ G.labs e then 0 else
            if v ∈ Ax ∨ T - h < G.deg w A v then (h - G.lossR w A v e) ^ 2 else 0)) := by
  unfold Phi
  rw [← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v ∈ G.labs e
  · simp only [hv, ite_true, mul_zero, add_zero]
    have h0 : G.eps w (G.kill A e) (G.cut Ax e) (T - h) v = 0 := by
      unfold eps; rw [deg_kill_self A hv]
      exact ef_zero _ (by linarith) (by simp [cut, hv])
    rw [h0]; nlinarith [sq_nonneg (G.eps w A Ax T v)]
  · simp only [hv, ite_false]
    have hcut : v ∈ G.cut Ax e ↔ v ∈ Ax := by simp [cut, hv]
    have hl := lossR_nonneg (G := G) A v e hw
    unfold eps
    rw [deg_kill, ef_congr hcut,
      show G.deg w A v - G.lossR w A v e - (T - h) =
        (G.deg w A v - T) + (h - G.lossR w A v e) by ring]
    refine (ef_step _ _ _).trans (add_le_add le_rfl (ite_mono_prop ?_ (sq_nonneg _)))
    rintro (h1 | h1 | h1)
    · exact Or.inl h1
    · right; linarith
    · right; linarith

/-- Change of the potential under a singleton move, label by label. -/
theorem step_single (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) (g : V)
    (hg : g ∉ Ax) (hT : 0 ≤ T) :
    G.Phi w U (G.drop A g) Ax T - G.Phi w U A Ax T ≤
      ∑ v ∈ U, (2 * G.eps w A Ax T v * (if v = g then 0 else - G.lossS w A v g)
        + (if v = g then 0 else (G.lossS w A v g) ^ 2)) := by
  unfold Phi
  rw [← sum_sub_distrib]
  refine sum_le_sum fun v _ => ?_
  by_cases hv : v = g
  · subst hv
    simp only [ite_true, mul_zero, add_zero]
    have h0 : G.eps w (G.drop A v) Ax T v = 0 := by
      unfold eps; rw [deg_drop_self]; exact ef_zero _ (by linarith) hg
    rw [h0]; nlinarith [sq_nonneg (G.eps w A Ax T v)]
  · simp only [hv, ite_false]
    unfold eps
    rw [deg_drop, show G.deg w A v - G.lossS w A v g - T =
        (G.deg w A v - T) + (- G.lossS w A v g) by ring]
    refine (ef_step _ _ _).trans (add_le_add le_rfl ?_)
    split_ifs
    · rw [neg_sq]
    · exact sq_nonneg _

/-- The cells lost at `v` by real moves, regrouped by the label they share with `f`. -/
theorem filter_real_eq (A : Finset α) {f : α} {v : V} (hv : v ∈ G.labs f) :
    A.filter (fun e => v ∉ G.labs e ∧ ¬ Disjoint (G.labs f) (G.labs e)) =
      ((G.labs f).erase v).biUnion (fun u => (A.filter (fun e => u ∈ G.labs e)).erase f) := by
  ext e
  simp only [mem_filter, mem_biUnion, mem_erase, not_disjoint_iff]
  constructor
  · rintro ⟨heA, hve, u, huf, hue⟩
    refine ⟨u, ⟨fun h => hve (h ▸ hue), huf⟩, fun h => hve (h ▸ hv), heA, hue⟩
  · rintro ⟨u, ⟨huv, huf⟩, hef, heA, hue⟩
    exact ⟨heA, fun hve => hef (eq_of_two huv hue hve huf hv), u, huf, hue⟩

theorem sum_real_inner (A : Finset α) {f : α} (hf : f ∈ A) {v : V} (hv : v ∈ G.labs f) :
    ∑ e ∈ A.filter (fun e => v ∉ G.labs e ∧ ¬ Disjoint (G.labs f) (G.labs e)), w e =
      ∑ u ∈ (G.labs f).erase v, (G.deg w A u - w f) := by
  rw [filter_real_eq A hv, sum_biUnion]
  · refine sum_congr rfl fun u hu => ?_
    rw [sum_erase_eq_sub (mem_filter.2 ⟨hf, (mem_erase.1 hu).2⟩)]
    rfl
  · intro u hu u' hu' huu'
    simp only [Function.onFun]
    rw [disjoint_left]
    intro e he he'
    rw [mem_coe, mem_erase] at hu hu'
    simp only [mem_erase, mem_filter] at he he'
    exact he.1 (eq_of_two huu' he.2.2 he'.2.2 hu.2 hu'.2)

/-- Weighted real losses at `v`, regrouped by the cells through `v`. -/
theorem sum_lossR (A : Finset α) (v : V) :
    ∑ e ∈ A.filter (fun e => v ∉ G.labs e), w e * G.lossR w A v e =
      ∑ f ∈ A.filter (fun f => v ∈ G.labs f), w f * ∑ u ∈ (G.labs f).erase v, (G.deg w A u - w f) := by
  unfold lossR
  simp_rw [mul_sum]
  rw [sum_comm' (t' := A.filter (fun f => v ∈ G.labs f))
    (s' := fun f => A.filter (fun e => v ∉ G.labs e ∧ ¬ Disjoint (G.labs f) (G.labs e)))]
  · refine sum_congr rfl fun f hf => ?_
    rw [mem_filter] at hf
    rw [← sum_mul, sum_real_inner A hf.1 hf.2, sum_mul]
    exact sum_congr rfl fun e _ => mul_comm _ _
  · intro e f
    simp only [mem_filter]; tauto

/-- Weighted singleton losses at `v`, regrouped by the cells through `v`. -/
theorem sum_lossS (A : Finset α) (S : Finset V) (μ : V → ℝ) (v : V) :
    ∑ g ∈ S.filter (fun g => g ≠ v), μ g * G.lossS w A v g =
      ∑ f ∈ A.filter (fun f => v ∈ G.labs f),
        w f * ∑ u ∈ (G.labs f).erase v, (if u ∈ S then μ u else 0) := by
  unfold lossS
  simp_rw [mul_sum]
  rw [sum_comm' (t' := A.filter (fun f => v ∈ G.labs f))
    (s' := fun f => S.filter (fun g => g ≠ v ∧ g ∈ G.labs f))]
  · refine sum_congr rfl fun f _ => ?_
    rw [← mul_sum, ← sum_filter, ← sum_mul, mul_comm]
    have : ((G.labs f).erase v).filter (fun u => u ∈ S) = S.filter (fun g => g ≠ v ∧ g ∈ G.labs f) := by
      ext u; simp only [mem_filter, mem_erase]; tauto
    rw [this]
  · intro g f
    simp only [mem_filter]; tauto

theorem le_deg {A : Finset α} {f : α} (hf : f ∈ A) {u : V} (hu : u ∈ G.labs f)
    (hw : ∀ f ∈ A, 0 ≤ w f) : w f ≤ G.deg w A u :=
  single_le_sum (fun g hg => hw g (mem_filter.1 hg).1) (mem_filter.2 ⟨hf, hu⟩)

/-- Assume all surviving cells have positive weight and the chosen cell’s labels
lie in `U`. For each of those labels, deleting mass equals the target plus the
label’s error, with the chosen cell’s weight subtracted on both sides. -/
theorem ident_E (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) {f : α} (hf : f ∈ A)
    {u : V} (hu : u ∈ G.labs f) (hU : G.labs f ⊆ U) (hw : ∀ f ∈ A, 0 < w f) :
    G.deg w A u - w f + (if u ∈ G.single w U A Ax T then T - G.deg w A u else 0) =
      T + G.eps w A Ax T u - w f := by
  have hd : w f ≤ G.deg w A u := le_deg hf hu (fun g hg => (hw g hg).le)
  have hpos : 0 < G.deg w A u := lt_of_lt_of_le (hw f hf) hd
  unfold eps ef single
  by_cases hax : u ∈ Ax
  · simp [hax]
  · by_cases hlt : G.deg w A u < T
    · have hmem : u ∈ U.filter (fun g => g ∉ Ax ∧ 0 < G.deg w A g ∧ G.deg w A g < T) :=
        mem_filter.2 ⟨hU hu, hax, hpos, hlt⟩
      rw [ite_eq_left hmem, ite_eq_right hax, max_eq_right (by linarith)]; ring
    · have hmem : u ∉ U.filter (fun g => g ∉ Ax ∧ 0 < G.deg w A g ∧ G.deg w A g < T) := by
        simp [hlt]
      rw [ite_eq_right hmem, ite_eq_right hax, max_eq_left (by linarith)]; ring

/-- The total loss at `v` over all moves that keep `v`. -/
theorem L_eq (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) (v : V)
    (hU : ∀ f ∈ A, G.labs f ⊆ U) (hw : ∀ f ∈ A, 0 < w f) :
    ∑ e ∈ A.filter (fun e => v ∉ G.labs e), w e * G.lossR w A v e +
      ∑ g ∈ (G.single w U A Ax T).filter (fun g => g ≠ v), (T - G.deg w A g) * G.lossS w A v g =
    ∑ f ∈ A.filter (fun f => v ∈ G.labs f),
      w f * ∑ u ∈ (G.labs f).erase v, (T + G.eps w A Ax T u - w f) := by
  rw [sum_lossR, sum_lossS, ← sum_add_distrib]
  refine sum_congr rfl fun f hf => ?_
  rw [mem_filter] at hf
  rw [← mul_add, ← sum_add_distrib]
  congr 1
  refine sum_congr rfl fun u hu => ?_
  exact ident_E U A Ax T hf.1 (mem_erase.1 hu).2 (hU f hf.1) hw

theorem sum_erase_abs_le (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) (v : V)
    (hU : ∀ f ∈ A, G.labs f ⊆ U) :
    ∑ f ∈ A.filter (fun f => v ∈ G.labs f), ∑ u ∈ (G.labs f).erase v, |G.eps w A Ax T u| ≤
      G.Hs w U A Ax T := by
  rw [sum_comm' (t' := U) (s' := fun u => A.filter (fun f => v ∈ G.labs f ∧ u ∈ (G.labs f).erase v))]
  · unfold Hs
    refine sum_le_sum fun u _ => ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_of_le_one_left (abs_nonneg _) ?_
    have : #(A.filter (fun f => v ∈ G.labs f ∧ u ∈ (G.labs f).erase v)) ≤ 1 := by
      refine card_le_one.2 fun e he f hf => ?_
      simp only [mem_filter, mem_erase] at he hf
      exact eq_of_two he.2.2.1 he.2.2.2 he.2.1 hf.2.2.2 hf.2.1
    exact_mod_cast this
  · intro f u
    simp only [mem_filter]
    constructor
    · rintro ⟨⟨hfA, hv⟩, hu⟩; exact ⟨⟨hfA, hv, hu⟩, hU f hfA (mem_erase.1 hu).2⟩
    · rintro ⟨⟨hfA, hv, hu⟩, _⟩; exact ⟨⟨hfA, hv⟩, hu⟩

/-- The loss formula is `3 T deg v` up to the absolute error and the self-weights. -/
theorem L_bound (U : Finset V) (A : Finset α) (Ax : Finset V) (T : ℝ) (v : V)
    (hU : ∀ f ∈ A, G.labs f ⊆ U) (hw : ∀ f ∈ A, 0 < w f ∧ w f ≤ 1) :
    |∑ f ∈ A.filter (fun f => v ∈ G.labs f),
        w f * ∑ u ∈ (G.labs f).erase v, (T + G.eps w A Ax T u - w f) - 3 * T * G.deg w A v| ≤
      G.Hs w U A Ax T + 3 * G.deg w A v := by
  have hsplit : ∀ f ∈ A.filter (fun f => v ∈ G.labs f),
      w f * ∑ u ∈ (G.labs f).erase v, (T + G.eps w A Ax T u - w f) =
        3 * T * w f + w f * ∑ u ∈ (G.labs f).erase v, (G.eps w A Ax T u - w f) := by
    intro f hf
    rw [mem_filter] at hf
    have : ∑ u ∈ (G.labs f).erase v, (T + G.eps w A Ax T u - w f) =
        ∑ u ∈ (G.labs f).erase v, T + ∑ u ∈ (G.labs f).erase v, (G.eps w A Ax T u - w f) := by
      rw [← sum_add_distrib]; exact sum_congr rfl fun _ _ => by ring
    rw [this, sum_const, card_erase_labs hf.2]; simp; ring
  rw [sum_congr rfl hsplit, sum_add_distrib, ← mul_sum]
  unfold deg
  rw [add_sub_cancel_left]
  refine (abs_sum_le_sum_abs _ _).trans ?_
  have key : ∀ f ∈ A.filter (fun f => v ∈ G.labs f),
      |w f * ∑ u ∈ (G.labs f).erase v, (G.eps w A Ax T u - w f)| ≤
        ∑ u ∈ (G.labs f).erase v, |G.eps w A Ax T u| + 3 * w f := by
    intro f hf
    rw [mem_filter] at hf
    obtain ⟨h0, h1⟩ := hw f hf.1
    rw [abs_mul, abs_of_pos h0]
    have hs : |∑ u ∈ (G.labs f).erase v, (G.eps w A Ax T u - w f)| ≤
        ∑ u ∈ (G.labs f).erase v, |G.eps w A Ax T u| + 3 * w f := by
      refine (abs_sum_le_sum_abs _ _).trans ?_
      have : ∑ u ∈ (G.labs f).erase v, |G.eps w A Ax T u - w f| ≤
          ∑ u ∈ (G.labs f).erase v, (|G.eps w A Ax T u| + w f) :=
        sum_le_sum fun u _ => (abs_sub _ _).trans (by rw [abs_of_pos h0])
      rw [sum_add_distrib, sum_const, card_erase_labs hf.2] at this
      simpa using this
    have hn : 0 ≤ |∑ u ∈ (G.labs f).erase v, (G.eps w A Ax T u - w f)| := abs_nonneg _
    nlinarith
  refine (sum_le_sum key).trans ?_
  rw [sum_add_distrib, ← mul_sum]
  exact add_le_add (sum_erase_abs_le U A Ax T v hU) le_rfl

/-- A surviving label loses at most four units in a real move. -/
theorem lossR_le_four (A : Finset α) {v : V} {e : α} (hv : v ∉ G.labs e)
    (hw : ∀ f ∈ A, 0 ≤ w f ∧ w f ≤ 1) : G.lossR w A v e ≤ 4 := by
  unfold lossR
  have hc : #(A.filter (fun f => v ∈ G.labs f ∧ ¬ Disjoint (G.labs f) (G.labs e))) ≤ 4 := by
    have hsub : A.filter (fun f => v ∈ G.labs f ∧ ¬ Disjoint (G.labs f) (G.labs e)) ⊆
        (G.labs e).biUnion (fun u => A.filter (fun f => v ∈ G.labs f ∧ u ∈ G.labs f)) := by
      intro f hf
      simp only [mem_filter, not_disjoint_iff] at hf
      obtain ⟨hfA, hvf, u, huf, hue⟩ := hf
      exact mem_biUnion.2 ⟨u, hue, mem_filter.2 ⟨hfA, hvf, huf⟩⟩
    refine (card_le_card hsub).trans ((card_biUnion_le).trans ?_)
    calc ∑ u ∈ G.labs e, #(A.filter (fun f => v ∈ G.labs f ∧ u ∈ G.labs f))
        ≤ ∑ _u ∈ G.labs e, 1 := sum_le_sum fun u hu =>
          card_pair_le A (fun h => hv (h ▸ hu))
      _ = 4 := by rw [sum_const, card_labs]; rfl
  calc ∑ f ∈ A.filter (fun f => v ∈ G.labs f ∧ ¬ Disjoint (G.labs f) (G.labs e)), w f
      ≤ ∑ _f ∈ A.filter (fun f => v ∈ G.labs f ∧ ¬ Disjoint (G.labs f) (G.labs e)), (1 : ℝ) :=
        sum_le_sum fun f hf => (hw f (mem_filter.1 hf).1).2
    _ ≤ 4 := by rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast hc

/-- A surviving label loses at most one unit in a singleton move. -/
theorem lossS_le_one (A : Finset α) {v g : V} (hv : v ≠ g)
    (hw : ∀ f ∈ A, 0 ≤ w f ∧ w f ≤ 1) : G.lossS w A v g ≤ 1 := by
  unfold lossS
  calc ∑ f ∈ A.filter (fun f => v ∈ G.labs f ∧ g ∈ G.labs f), w f
      ≤ ∑ _f ∈ A.filter (fun f => v ∈ G.labs f ∧ g ∈ G.labs f), (1 : ℝ) :=
        sum_le_sum fun f hf => (hw f (mem_filter.1 hf).1).2
    _ ≤ 1 := by
      rw [sum_const, nsmul_eq_mul, mul_one]; exact_mod_cast card_pair_le A hv

/-- The singleton move at `g` costs at most three times its degree in total loss. -/
theorem sum_lossS_le (U : Finset V) (A : Finset α) (g : V) (hw : ∀ f ∈ A, 0 ≤ w f) :
    ∑ v ∈ U.filter (fun v => v ≠ g), G.lossS w A v g ≤ 3 * G.deg w A g := by
  unfold lossS deg
  rw [sum_comm' (t' := A.filter (fun f => g ∈ G.labs f))
    (s' := fun f => U.filter (fun v => v ≠ g ∧ v ∈ G.labs f))]
  · rw [mul_sum]
    refine sum_le_sum fun f hf => ?_
    rw [mem_filter] at hf
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hw f hf.1)
    have : #(U.filter (fun v => v ≠ g ∧ v ∈ G.labs f)) ≤ 3 := by
      rw [← card_erase_labs hf.2]
      refine card_le_card fun v hv => ?_
      simp only [mem_filter] at hv; exact mem_erase.2 hv.2
    exact_mod_cast this
  · intro v f; simp only [mem_filter]; tauto

/-- Non-axis labels carry at most twice the total weight. -/
theorem sum_deg_off (U : Finset V) (A : Finset α) (Ax : Finset V)
    (hw : ∀ f ∈ A, 0 ≤ w f) (hAx : ∀ f ∈ A, G.lab f 0 ∈ Ax ∧ G.lab f 1 ∈ Ax) :
    ∑ g ∈ U.filter (fun g => g ∉ Ax), G.deg w A g ≤ 2 * mass w A := by
  unfold deg mass
  rw [sum_comm' (t' := A) (s' := fun f => U.filter (fun g => g ∉ Ax ∧ g ∈ G.labs f))]
  · rw [mul_sum]
    refine sum_le_sum fun f hf => ?_
    rw [sum_const, nsmul_eq_mul]
    refine mul_le_mul_of_nonneg_right ?_ (hw f hf)
    have hsub : U.filter (fun g => g ∉ Ax ∧ g ∈ G.labs f) ⊆ {G.lab f 2, G.lab f 3} := by
      intro g hg
      simp only [mem_filter] at hg
      obtain ⟨k, rfl⟩ := mem_labs.1 hg.2.2
      fin_cases k
      · exact absurd (hAx f hf).1 hg.2.1
      · exact absurd (hAx f hf).2 hg.2.1
      · simp
      · simp
    have : #(U.filter (fun g => g ∉ Ax ∧ g ∈ G.labs f)) ≤ 2 :=
      (card_le_card hsub).trans (card_insert_le _ _)
    exact_mod_cast this
  · intro g f; simp only [mem_filter]; tauto

theorem rearr {ι : Type*} (B : Finset ι) (U : Finset V) (c : ι → ℝ) (a : V → ℝ)
    (b r : V → ι → ℝ) :
    ∑ e ∈ B, c e * ∑ v ∈ U, (2 * a v * b v e + r v e) =
      ∑ v ∈ U, 2 * a v * ∑ e ∈ B, c e * b v e + ∑ e ∈ B, c e * ∑ v ∈ U, r v e := by
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  exact sum_congr rfl fun v _ => sum_congr rfl fun e _ => by ring

/-- **Drift.** The mass-weighted change of the potential over all real and
candidate singleton moves. -/
theorem drift (U : Finset V) (A : Finset α) (Ax : Finset V) (T h M c₁ N : ℝ)
    (hU : ∀ f ∈ A, G.labs f ⊆ U) (hw : ∀ f ∈ A, 0 < w f ∧ w f ≤ 1)
    (hAx : ∀ f ∈ A, G.lab f 0 ∈ Ax ∧ G.lab f 1 ∈ Ax)
    (hh : 0 ≤ h) (hh3 : h ≤ 3) (hT : h ≤ T)
    (hM : ∀ v ∈ U, G.deg w A v ≤ M)
    (hgap : ∀ v ∈ U, |h * (mass w A - G.deg w A v) - 3 * T ^ 2| ≤ c₁)
    (hN : (#(U.filter (fun v => v ∈ Ax ∨ T - h < G.deg w A v)) : ℝ) ≤ N) :
    ∑ e ∈ A, w e * (G.Phi w U (G.kill A e) (G.cut Ax e) (T - h) - G.Phi w U A Ax T) +
      ∑ g ∈ G.single w U A Ax T,
        (T - G.deg w A g) * (G.Phi w U (G.drop A g) Ax T - G.Phi w U A Ax T) ≤
      2 * G.Hs w U A Ax T * (c₁ + G.Hs w U A Ax T + 3 * M) + 16 * N * mass w A +
        6 * T * mass w A := by
  have hw0 : ∀ f ∈ A, 0 ≤ w f := fun f hf => (hw f hf).1.le
  have hw1 : ∀ f ∈ A, 0 ≤ w f ∧ w f ≤ 1 := fun f hf => ⟨hw0 f hf, (hw f hf).2⟩
  have hT0 : 0 ≤ T := le_trans hh hT
  have hμ : ∀ g ∈ G.single w U A Ax T, 0 ≤ T - G.deg w A g := fun g hg => by
    have := (mem_filter.1 hg).2.2.2; linarith
  -- one-move bounds, weighted
  refine (add_le_add
    (sum_le_sum fun e he => mul_le_mul_of_nonneg_left (step_real U A Ax T h e hw0 hh hT) (hw0 e he))
    (sum_le_sum fun g hg => mul_le_mul_of_nonneg_left
      (step_single U A Ax T g (mem_filter.1 hg).2.1 hT0) (hμ g hg))).trans ?_
  rw [rearr, rearr]
  -- the linear part
  have hlin : ∀ v ∈ U,
      2 * G.eps w A Ax T v *
          (∑ e ∈ A, w e * (if v ∈ G.labs e then 0 else h - G.lossR w A v e)) +
        2 * G.eps w A Ax T v *
          (∑ g ∈ G.single w U A Ax T,
            (T - G.deg w A g) * (if v = g then 0 else - G.lossS w A v g)) ≤
        2 * |G.eps w A Ax T v| * (c₁ + G.Hs w U A Ax T + 3 * M) := by
    intro v hv
    have eR : ∑ e ∈ A, w e * (if v ∈ G.labs e then 0 else h - G.lossR w A v e) =
        h * (mass w A - G.deg w A v) -
          ∑ e ∈ A.filter (fun e => v ∉ G.labs e), w e * G.lossR w A v e := by
      have h1 : ∑ e ∈ A, w e * (if v ∈ G.labs e then 0 else h - G.lossR w A v e) =
          ∑ e ∈ A.filter (fun e => v ∉ G.labs e), w e * (h - G.lossR w A v e) := by
        rw [sum_filter]; exact sum_congr rfl fun e _ => by split_ifs <;> simp_all
      have h2 := sum_filter_add_sum_filter_not A (fun e => v ∈ G.labs e) w
      have h3 : ∑ e ∈ A.filter (fun e => v ∉ G.labs e), w e = mass w A - G.deg w A v := by
        unfold mass deg; linarith
      rw [h1, ← h3, mul_sum, ← sum_sub_distrib]
      exact sum_congr rfl fun e _ => by ring
    have eS : ∑ g ∈ G.single w U A Ax T,
          (T - G.deg w A g) * (if v = g then 0 else - G.lossS w A v g) =
        - ∑ g ∈ (G.single w U A Ax T).filter (fun g => g ≠ v),
            (T - G.deg w A g) * G.lossS w A v g := by
      rw [sum_filter, ← sum_neg_distrib]
      exact sum_congr rfl fun g _ => by
        by_cases hg : v = g
        · simp [hg]
        · simp [hg, Ne.symm hg]
    have hL := L_eq U A Ax T v hU (fun f hf => (hw f hf).1)
    have hLb := L_bound U A Ax T v hU hw
    set L := ∑ f ∈ A.filter (fun f => v ∈ G.labs f),
      w f * ∑ u ∈ (G.labs f).erase v, (T + G.eps w A Ax T u - w f) with hLdef
    set ε := G.eps w A Ax T v with hεdef
    set d := G.deg w A v with hd
    have hlv : (∑ e ∈ A, w e * (if v ∈ G.labs e then 0 else h - G.lossR w A v e)) +
        (∑ g ∈ G.single w U A Ax T,
          (T - G.deg w A g) * (if v = g then 0 else - G.lossS w A v g)) =
        h * (mass w A - d) - L := by rw [eR, eS, ← hL]; ring
    have hεsq : ε * (d - T) = ε ^ 2 := ef_mul _ _
    have hX : |h * (mass w A - d) - L + 3 * T * (d - T)| ≤ c₁ + G.Hs w U A Ax T + 3 * M := by
      have e1 : h * (mass w A - d) - L + 3 * T * (d - T) =
          (h * (mass w A - d) - 3 * T ^ 2) - (L - 3 * T * d) := by ring
      rw [e1]
      refine (abs_sub _ _).trans ?_
      have := hgap v hv
      have := hM v hv
      linarith
    rw [← mul_add, hlv]
    have e2 : 2 * ε * (h * (mass w A - d) - L) =
        2 * ε * (h * (mass w A - d) - L + 3 * T * (d - T)) - 6 * T * (ε * (d - T)) := by ring
    rw [e2, hεsq]
    have h6 : 0 ≤ 6 * T * ε ^ 2 := by positivity
    have h7 : 2 * ε * (h * (mass w A - d) - L + 3 * T * (d - T)) ≤
        2 * |ε| * |h * (mass w A - d) - L + 3 * T * (d - T)| := by
      have := le_abs_self (ε * (h * (mass w A - d) - L + 3 * T * (d - T)))
      rw [abs_mul] at this; linarith
    have h8 := mul_le_mul_of_nonneg_left hX (by positivity : (0:ℝ) ≤ 2 * |ε|)
    linarith
  -- remainders of real moves
  have hremR : ∑ e ∈ A, w e * ∑ v ∈ U, (if v ∈ G.labs e then 0 else
      if v ∈ Ax ∨ T - h < G.deg w A v then (h - G.lossR w A v e) ^ 2 else 0) ≤
      16 * N * mass w A := by
    have per : ∀ e ∈ A, ∑ v ∈ U, (if v ∈ G.labs e then 0 else
        if v ∈ Ax ∨ T - h < G.deg w A v then (h - G.lossR w A v e) ^ 2 else 0) ≤ 16 * N := by
      intro e _
      calc _ ≤ ∑ v ∈ U, (if v ∈ Ax ∨ T - h < G.deg w A v then (16 : ℝ) else 0) := by
            refine sum_le_sum fun v _ => ?_
            by_cases hve : v ∈ G.labs e
            · simp only [hve, ite_true]; split_ifs <;> norm_num
            · simp only [hve, ite_false]
              have l0 := lossR_nonneg (G := G) A v e hw0
              have l4 := lossR_le_four (G := G) A hve hw1
              split_ifs
              · nlinarith
              · exact le_rfl
        _ = 16 * #(U.filter (fun v => v ∈ Ax ∨ T - h < G.deg w A v)) := by
            rw [← sum_filter, sum_const, nsmul_eq_mul, mul_comm]
        _ ≤ 16 * N := by linarith
    calc _ ≤ ∑ e ∈ A, w e * (16 * N) :=
          sum_le_sum fun e he => mul_le_mul_of_nonneg_left (per e he) (hw0 e he)
      _ = 16 * N * mass w A := by rw [← sum_mul, mass]; ring
  -- remainders of singleton moves
  have hremS : ∑ g ∈ G.single w U A Ax T, (T - G.deg w A g) *
      ∑ v ∈ U, (if v = g then 0 else (G.lossS w A v g) ^ 2) ≤ 6 * T * mass w A := by
    have per : ∀ g ∈ G.single w U A Ax T,
        (T - G.deg w A g) * ∑ v ∈ U, (if v = g then 0 else (G.lossS w A v g) ^ 2) ≤
          3 * T * G.deg w A g := by
      intro g hg
      have hdg := deg_nonneg (G := G) A g hw0
      have hin : ∑ v ∈ U, (if v = g then 0 else (G.lossS w A v g) ^ 2) ≤ 3 * G.deg w A g := by
        refine le_trans ?_ (sum_lossS_le U A g hw0)
        rw [sum_filter]
        refine sum_le_sum fun v _ => ?_
        by_cases hvg : v = g
        · simp [hvg]
        · simp only [hvg, ite_false, ne_eq, not_false_eq_true, ite_true]
          have l0 := lossS_nonneg (G := G) A v g hw0
          have l1 := lossS_le_one (G := G) A hvg hw1
          nlinarith
      have hin0 : 0 ≤ ∑ v ∈ U, (if v = g then 0 else (G.lossS w A v g) ^ 2) :=
        sum_nonneg fun v _ => by split_ifs <;> positivity
      have := mul_le_mul_of_nonneg_left hin (hμ g hg)
      nlinarith
    have hsub : G.single w U A Ax T ⊆ U.filter (fun g => g ∉ Ax) := fun g hg => by
      simp only [single, mem_filter] at hg ⊢; exact ⟨hg.1, hg.2.1⟩
    calc _ ≤ ∑ g ∈ G.single w U A Ax T, 3 * T * G.deg w A g := sum_le_sum per
      _ = 3 * T * ∑ g ∈ G.single w U A Ax T, G.deg w A g := by rw [mul_sum]
      _ ≤ 3 * T * ∑ g ∈ U.filter (fun g => g ∉ Ax), G.deg w A g := by
          refine mul_le_mul_of_nonneg_left ?_ (by positivity)
          exact sum_le_sum_of_subset_of_nonneg hsub fun g _ _ => deg_nonneg A g hw0
      _ ≤ 3 * T * (2 * mass w A) :=
          mul_le_mul_of_nonneg_left (sum_deg_off U A Ax hw0 hAx) (by positivity)
      _ = 6 * T * mass w A := by ring
  -- assemble
  have hsum : ∑ v ∈ U, 2 * G.eps w A Ax T v *
        (∑ e ∈ A, w e * (if v ∈ G.labs e then 0 else h - G.lossR w A v e)) +
      ∑ v ∈ U, 2 * G.eps w A Ax T v *
        (∑ g ∈ G.single w U A Ax T,
          (T - G.deg w A g) * (if v = g then 0 else - G.lossS w A v g)) ≤
      2 * G.Hs w U A Ax T * (c₁ + G.Hs w U A Ax T + 3 * M) := by
    rw [← sum_add_distrib]
    refine (sum_le_sum hlin).trans (le_of_eq ?_)
    unfold Hs
    rw [mul_sum, sum_mul]
  linarith

end Lin

end Queens.Rounding
