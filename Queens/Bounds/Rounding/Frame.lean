import Mathlib.Basic.Real.Basic
import Mathlib.Data.Fintype.Prod
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
# Free board frames

After pinned rows and columns are removed, `m` free rows and `m` free columns
remain. They are indexed by `Fin m` (their rank) and keep their physical
coordinates `r` and `c`, which are injective. A cell lies on the sum diagonal
`r i + c j` and the difference diagonal `r i - c j`.
-/

namespace Queens.Rounding

open Finset

abbrev Cell (m : ℕ) := Fin m × Fin m

structure Frame (m : ℕ) where
  r : Fin m → ℤ
  c : Fin m → ℤ
  r_inj : Function.Injective r
  c_inj : Function.Injective c

namespace Frame

variable {m : ℕ} (F : Frame m)

/-- Sum diagonal of a cell. -/
def sm (e : Cell m) : ℤ := F.r e.1 + F.c e.2
/-- Difference diagonal of a cell. -/
def df (e : Cell m) : ℤ := F.r e.1 - F.c e.2

/-- Two cells share a diagonal. -/
def Clash (e f : Cell m) : Prop := F.sm e = F.sm f ∨ F.df e = F.df f

instance (e f : Cell m) : Decidable (F.Clash e f) :=
  inferInstanceAs (Decidable (_ ∨ _))

theorem clash_comm {e f : Cell m} : F.Clash e f ↔ F.Clash f e := by
  unfold Clash; constructor <;> rintro (h | h) <;> simp [h]

/-- Two cells that may both be queens: distinct row, column and diagonals. -/
def Compat (e f : Cell m) : Prop := e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧ ¬ F.Clash e f

theorem compat_comm {e f : Cell m} (h : F.Compat e f) : F.Compat f e :=
  ⟨Ne.symm h.1, Ne.symm h.2.1, fun h' => h.2.2 ((F.clash_comm).1 h')⟩

instance compat_symm : Std.Symm F.Compat := ⟨fun _ _ h => F.compat_comm h⟩

/-- A partial placement of nonattacking queens on free axes. -/
def Rainbow (P : Finset (Cell m)) : Prop := (P : Set (Cell m)).Pairwise F.Compat

variable {F}

theorem Rainbow.eq_of_row {P : Finset (Cell m)} (h : F.Rainbow P) {e f : Cell m}
    (he : e ∈ P) (hf : f ∈ P) (hr : e.1 = f.1) : e = f := by
  by_contra hne
  exact (h he hf hne).1 hr

theorem Rainbow.eq_of_col {P : Finset (Cell m)} (h : F.Rainbow P) {e f : Cell m}
    (he : e ∈ P) (hf : f ∈ P) (hc : e.2 = f.2) : e = f := by
  by_contra hne
  exact (h he hf hne).2.1 hc

theorem Rainbow.mono {P Q : Finset (Cell m)} (h : F.Rainbow P) (hQ : Q ⊆ P) :
    F.Rainbow Q :=
  Set.Pairwise.mono (by exact_mod_cast hQ) h

theorem Rainbow.card_le {P : Finset (Cell m)} (h : F.Rainbow P) : P.card ≤ m := by
  have : P.card = (P.image Prod.fst).card := by
    rw [card_image_of_injOn]
    intro e he f hf hef
    exact h.eq_of_row he hf hef
  rw [this]
  simpa using card_le_univ (P.image Prod.fst)

/-- At most two cells of a fixed row clash with a given cell. -/
theorem clash_row_card (S : Finset (Cell m)) (i : Fin m) (f : Cell m) :
    (S.filter (fun e => e.1 = i ∧ F.Clash e f)).card ≤ 2 := by
  have hsub : S.filter (fun e => e.1 = i ∧ F.Clash e f) ⊆
      S.filter (fun e => e.1 = i ∧ F.sm e = F.sm f) ∪
        S.filter (fun e => e.1 = i ∧ F.df e = F.df f) := by
    intro e he
    simp only [mem_filter, mem_union] at he ⊢
    rcases he with ⟨hS, hi, h | h⟩
    · exact Or.inl ⟨hS, hi, h⟩
    · exact Or.inr ⟨hS, hi, h⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 : (S.filter (fun e => e.1 = i ∧ F.sm e = F.sm f)).card ≤ 1 := by
    refine card_le_one.2 (fun a ha b hb => ?_)
    have ha := (mem_filter.1 ha).2
    have hb := (mem_filter.1 hb).2
    simp only [sm] at ha hb
    have hab : a.1 = b.1 := ha.1.trans hb.1.symm
    have e1 := ha.2
    have e2 := hb.2
    rw [hab] at e1
    have hc : F.c a.2 = F.c b.2 := by linarith
    exact Prod.ext hab (F.c_inj hc)
  have h2 : (S.filter (fun e => e.1 = i ∧ F.df e = F.df f)).card ≤ 1 := by
    refine card_le_one.2 (fun a ha b hb => ?_)
    have ha := (mem_filter.1 ha).2
    have hb := (mem_filter.1 hb).2
    simp only [df] at ha hb
    have hab : a.1 = b.1 := ha.1.trans hb.1.symm
    have e1 := ha.2
    have e2 := hb.2
    rw [hab] at e1
    have hc : F.c a.2 = F.c b.2 := by linarith
    exact Prod.ext hab (F.c_inj hc)
  omega

/-- At most two cells of a fixed column clash with a given cell. -/
theorem clash_col_card (S : Finset (Cell m)) (j : Fin m) (f : Cell m) :
    (S.filter (fun e => e.2 = j ∧ F.Clash e f)).card ≤ 2 := by
  have hsub : S.filter (fun e => e.2 = j ∧ F.Clash e f) ⊆
      S.filter (fun e => e.2 = j ∧ F.sm e = F.sm f) ∪
        S.filter (fun e => e.2 = j ∧ F.df e = F.df f) := by
    intro e he
    simp only [mem_filter, mem_union] at he ⊢
    rcases he with ⟨hS, hi, h | h⟩
    · exact Or.inl ⟨hS, hi, h⟩
    · exact Or.inr ⟨hS, hi, h⟩
  refine (card_le_card hsub).trans ((card_union_le _ _).trans ?_)
  have h1 : (S.filter (fun e => e.2 = j ∧ F.sm e = F.sm f)).card ≤ 1 := by
    refine card_le_one.2 (fun a ha b hb => ?_)
    have ha := (mem_filter.1 ha).2
    have hb := (mem_filter.1 hb).2
    simp only [sm] at ha hb
    have hab : a.2 = b.2 := ha.1.trans hb.1.symm
    have e1 := ha.2
    have e2 := hb.2
    rw [hab] at e1
    have hc : F.r a.1 = F.r b.1 := by linarith
    exact Prod.ext (F.r_inj hc) hab
  have h2 : (S.filter (fun e => e.2 = j ∧ F.df e = F.df f)).card ≤ 1 := by
    refine card_le_one.2 (fun a ha b hb => ?_)
    have ha := (mem_filter.1 ha).2
    have hb := (mem_filter.1 hb).2
    simp only [df] at ha hb
    have hab : a.2 = b.2 := ha.1.trans hb.1.symm
    have e1 := ha.2
    have e2 := hb.2
    rw [hab] at e1
    have hc : F.r a.1 = F.r b.1 := by linarith
    exact Prod.ext (F.r_inj hc) hab
  omega

end Frame

end Queens.Rounding
