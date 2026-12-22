import Queens.Bounds.Off189.Single
import Mathlib.Data.Fintype.Pigeonhole

namespace Queens.Six192
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def Low (t a : G) : Prop := 0 < (t*a).val ∧ 4*(t*a).val < N

omit [NeZero N] in
theorem unit (rough : 10000 < N.minFac) {d : ℕ} (pos : 0 < d) (le : d ≤ 4096) :
    IsUnit (d : G) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  have hp := Nat.gcd_pos_of_pos_left N pos
  have hl := Nat.gcd_le_left N pos
  by_contra ne
  have := Nat.minFac_le_of_dvd (show 2 ≤ d.gcd N by omega) (Nat.gcd_dvd_right d N)
  omega

theorem close {a b : G} (h : 4*a.val/N = 4*b.val/N) (gt : b.val < a.val) :
    0 < (a-b).val ∧ 4*(a-b).val < N := by
  have p := Nat.mod_lt (4*a.val) (NeZero.pos N)
  have u := Nat.mod_add_div (4*a.val) N
  have v := Nat.mod_add_div (4*b.val) N
  rw [h] at u
  rw [ZMod.val_sub gt.le]
  omega

theorem quarter (rough : 10000 < N.minFac) (A : Finset G) (size : #A ≤ 6)
    (nz : 0 ∉ A) :
    ∃ t : G, IsUnit t ∧ ∀ a ∈ A, Low t a ∨ Low t (-a) := by
  let f : Fin 4097 → (a : ↥A) → Fin 4 :=
    fun i a => ⟨4*((i.val:G)*a.val).val/N,
      (Nat.div_lt_iff_lt_mul (NeZero.pos N)).mpr
        (Nat.mul_lt_mul_of_pos_left (ZMod.val_lt _) (by decide))⟩
  have small : Fintype.card (↥A → Fin 4) < Fintype.card (Fin 4097) := by
    simp only [Fintype.card_fun,Fintype.card_fin,Fintype.card_coe]
    exact lt_of_le_of_lt (Nat.pow_le_pow_right (by decide : 0 < 4) size) (by decide)
  obtain ⟨i,j,ne,h⟩ := Fintype.exists_ne_map_eq_of_card_lt f small
  have ex : ∃ i j : Fin 4097, j.val < i.val ∧ f i = f j := by
    have ne' : i.val ≠ j.val := fun e => ne (Fin.ext e)
    rcases lt_or_gt_of_ne ne' with ij | ji
    · exact ⟨j,i,ij,h.symm⟩
    · exact ⟨i,j,ji,h⟩
  obtain ⟨u,v,vu,eq⟩ := ex
  have inv : IsUnit ((u.val:G)-v.val) := by
    rw [← Nat.cast_sub vu.le]
    exact unit rough (by omega) (by omega)
  refine ⟨_,inv,?_⟩
  intro a ha
  have same : 4*((u.val:G)*a).val/N = 4*((v.val:G)*a).val/N :=
    congrArg Fin.val (congrFun eq ⟨a,ha⟩)
  have diff : ((u.val:G)*a).val ≠ ((v.val:G)*a).val := by
    intro e
    have s : (u.val:G)*a = (v.val:G)*a := ZMod.val_injective N e
    have z := inv.mul_right_inj.mp (show ((u.val:G)-v.val)*a = _ * 0 by rw [sub_mul,s,sub_self,mul_zero])
    exact nz (z ▸ ha)
  unfold Low
  rw [mul_neg,sub_mul,neg_sub]
  rcases lt_or_gt_of_ne diff with lt|gt
  · exact Or.inr (close same.symm lt)
  · exact Or.inl (close same gt)

#print axioms quarter
end
end Queens.Six192
