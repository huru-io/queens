import Mathlib.Data.ZMod.Basic
import Mathlib.GroupTheory.Index
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Algebra.BigOperators.Group.List.Basic
import Mathlib.Data.Fintype.Prod

/-!
An elementary diameter estimate for the difference graph of a dense subset of
a cyclic group. The steps are ordinary differences of *members of B*.
-/

namespace Queens.Endpoint168

variable {N : ℕ} [NeZero N]

def Steps (B : Finset (ZMod N)) (w : List (ZMod N)) : Prop :=
  ∀ d ∈ w, ∃ a ∈ B, ∃ b ∈ B, d = a - b

omit [NeZero N] in
private theorem neg_sum (w : List (ZMod N)) :
    (w.map (fun x => -x)).sum = -w.sum := by
  induction w with
  | nil => simp
  | cons x xs ih => simp [ih, add_comm]

private def reachable (B : Finset (ZMod N)) : AddSubgroup (ZMod N) where
  carrier := {u | ∃ w, Steps B w ∧ w.sum = u}
  zero_mem' := ⟨[], by simp [Steps], by simp⟩
  add_mem' := by
    rintro _ _ ⟨v,hv,rfl⟩ ⟨w,hw,rfl⟩
    refine ⟨v ++ w, ?_, List.sum_append⟩
    intro d hd
    exact (List.mem_append.mp hd).elim (hv d) (hw d)
  neg_mem' := by
    rintro _ ⟨w,hw,rfl⟩
    refine ⟨w.map (fun x => -x), ?_, neg_sum w⟩
    intro d hd
    obtain ⟨x,hx,rfl⟩ := List.mem_map.mp hd
    obtain ⟨a,ha,b,hb,h⟩ := hw x hx
    exact ⟨b,hb,a,ha, by rw [h, neg_sub]⟩

private theorem gen (B : Finset (ZMod N)) (density : N ≤ 20 * B.card)
    (rough : 20 < N.minFac) : reachable B = ⊤ := by
  have hn : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  obtain ⟨b,hb⟩ := Finset.card_pos.mp (show 0 < B.card by omega)
  let f : ↥B → ↥(reachable B) := fun a =>
    ⟨a.val - b, [a.val - b], by
      intro d hd
      exact ⟨a.val,a.property,b,hb,List.mem_singleton.mp hd⟩, by simp⟩
  have inj : Function.Injective f := by
    intro a c h
    have he : a.val - b = c.val - b := congrArg Subtype.val h
    apply Subtype.ext
    exact sub_left_inj.mp he
  have size := Nat.card_le_card_of_injective f inj
  have sc : Nat.card ↥B = B.card := by simp [Nat.card_eq_fintype_card]
  rw [sc] at size
  have eq := (reachable B).index_mul_card
  rw [Nat.card_eq_fintype_card (α := ZMod N), ZMod.card] at eq
  have pos : 0 < Nat.card ↥(reachable B) := by omega
  have hi : (reachable B).index ≤ 20 := by
    apply Nat.le_of_mul_le_mul_right _ pos
    rw [eq]
    omega
  have nz : (reachable B).index ≠ 0 := by
    intro h
    rw [h, zero_mul] at eq
    omega
  apply AddSubgroup.index_eq_one.mp
  by_contra ne
  have := Nat.minFac_le_of_dvd (show 2 ≤ (reachable B).index by omega) (show
      (reachable B).index ∣ N from ⟨_, eq.symm⟩)
  omega

/-- Along a shortest word, even-position translates of B are disjoint. -/
private theorem short (B : Finset (ZMod N)) (density : N ≤ 20 * B.card)
    (w : List (ZMod N)) (hw : Steps B w)
    (least : ∀ v, Steps B v → v.sum = w.sum → w.length ≤ v.length) :
    w.length < 40 := by
  by_contra! h
  let s : Fin 21 → ZMod N := fun i => (w.take (2 * i.val)).sum
  have sep (i j : Fin 21) (a b : ↥B) (hij : i < j)
      (he : s i + a.val = s j + b.val) : False := by
    let v := w.take (2*i.val) ++ ((a.val - b.val) :: w.drop (2*j.val))
    have hv : Steps B v := by
      intro d hd
      rcases List.mem_append.mp hd with ha | ha
      · exact hw d (List.mem_of_mem_take ha)
      · rcases List.mem_cons.mp ha with e | hb
        · exact ⟨a.val,a.property,b.val,b.property,e⟩
        · exact hw d (List.mem_of_mem_drop hb)
    have cut : s i + (a.val - b.val) = s j := by
      rw [← add_sub_assoc, he, add_sub_cancel_right]
    have vs : v.sum = w.sum := by
      unfold v
      rw [List.sum_append, List.sum_cons, ← add_assoc]
      unfold s at cut
      rw [cut, ← List.sum_append, List.take_append_drop]
    have length := least v hv vs
    simp only [v,List.length_append,List.length_take,List.length_cons,List.length_drop] at length
    omega
  let F : Fin 21 × ↥B → ZMod N := fun p => s p.1 + p.2.val
  have inj : Function.Injective F := by
    rintro ⟨i,a⟩ ⟨j,b⟩ eq
    change s i + a.val = s j + b.val at eq
    rcases lt_trichotomy i j with hlt|he|hgt
    · exact (sep i j a b hlt eq).elim
    · subst j
      have : a = b := Subtype.ext (add_left_cancel eq)
      rw [this]
    · exact (sep j i b a hgt eq.symm).elim
  have size := Fintype.card_le_of_injective F inj
  rw [ZMod.card] at size
  have too : 21 * B.card ≤ N := by simpa using size
  have : 0 < N := Nat.pos_of_ne_zero (NeZero.ne N)
  omega

/-- If `N.minFac > 20` and `20 |B| ≥ N`, every residue modulo N is a sum of fewer
than forty differences of elements of B. -/
theorem cover (B : Finset (ZMod N)) (density : N ≤ 20 * B.card)
    (rough : 20 < N.minFac) (u : ZMod N) :
    ∃ w : List (ZMod N), Steps B w ∧ w.sum = u ∧ w.length < 40 := by
  classical
  have hu : u ∈ reachable B := by rw [gen B density rough]; trivial
  obtain ⟨v,hv,e⟩ := hu
  have h : ∃ n, ∃ w : List (ZMod N), Steps B w ∧ w.sum = u ∧ w.length = n :=
    ⟨v.length,v,hv,e,rfl⟩
  obtain ⟨w,hw,he,hn⟩ := Nat.find_spec h
  refine ⟨w,hw,he,short B density w hw ?_⟩
  intro l hl eq
  rw [hn]
  exact Nat.find_min' h ⟨l,hl,eq.trans he,rfl⟩
/-- Under the covering hypotheses, a subadditive cost vanishing at zero and bounded by K ≥ 0 on differences of elements of B is bounded by 40K everywhere. -/
theorem global_cost (B : Finset (ZMod N)) (density : N ≤ 20 * B.card)
    (rough : 20 < N.minFac) (cost : ZMod N → ℝ) (zero : cost 0 = 0)
    (triangle : ∀ a b, cost (a + b) ≤ cost a + cost b)
    (K : ℝ) (nonneg : 0 ≤ K)
    (step : ∀ a ∈ B, ∀ b ∈ B, cost (a - b) ≤ K) (u : ZMod N) :
    cost u ≤ 40 * K := by
  have bound (v : List (ZMod N)) (hv : Steps B v) :
      cost v.sum ≤ v.length * K := by
    induction v with
    | nil => simp [zero]
    | cons x xs ih =>
      obtain ⟨a,ha,b,hb,eq⟩ := hv x (by simp)
      have sub : Steps B xs := fun d hd => hv d (List.mem_cons_of_mem x hd)
      have hx : cost x ≤ K := eq.symm ▸ step a ha b hb
      simp only [List.sum_cons,List.length_cons,Nat.cast_add,Nat.cast_one]
      linarith [triangle x xs.sum, ih sub]
  obtain ⟨w,hw,he,hl⟩ := cover B density rough u
  have ln : (w.length : ℝ) ≤ 40 := by exact_mod_cast hl.le
  rw [← he]
  exact (bound w hw).trans (mul_le_mul_of_nonneg_right ln nonneg)

#print axioms cover
#print axioms global_cost
end Queens.Endpoint168
