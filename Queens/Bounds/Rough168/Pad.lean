import Queens.Bounds.Audit168.Limit
import Mathlib.Data.Nat.Prime.Basic

namespace Queens.Rough168
open Finset Audit159

private def num (a i : ℕ) := 6 * (a+i) + 1

private theorem step (a i j : ℕ) (lt : i < j)
    (eq : (num a i).minFac = (num a j).minFac) (hi : 0 < a) :
    (num a i).minFac ≤ j - i := by
  let p := (num a i).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by unfold num; omega)
  have h : p ∣ num a i := Nat.minFac_dvd _
  have h' : p ∣ num a j := by unfold p; rw [eq]; exact Nat.minFac_dvd _
  have h6 : ¬p ∣ 6 := by
    intro he
    have d : p ∣ 6*(a+i) := he.trans (Nat.dvd_mul_right _ _)
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right d).mpr h))
  have diff := Nat.dvd_sub h' h
  rw [show num a j - num a i = 6*(j-i) by unfold num; omega] at diff
  exact Nat.le_of_dvd (by omega) ((hp.dvd_mul.mp diff).resolve_left h6)

private theorem classified (a i : ℕ) (hi : 0 < a)
    (h : (num a i).minFac ≤ 20) :
    let p := (num a i).minFac
    p = 5 ∨ p = 7 ∨ p = 11 ∨ p = 13 ∨ p = 17 ∨ p = 19 := by
  let p := (num a i).minFac
  have hp : Nat.Prime p := Nat.minFac_prime (by unfold num; omega)
  have h0 : p ∣ 6*(a+i)+1 := Nat.minFac_dvd (num a i)
  have c : ∀ v : Fin 21, Nat.Prime v.val → v.val = 2 ∨ v.val = 3 ∨ v.val = 5 ∨
      v.val = 7 ∨ v.val = 11 ∨ v.val = 13 ∨ v.val = 17 ∨ v.val = 19 := by decide
  rcases c ⟨p,by omega⟩ hp with e|e|e
  · change p = 2 at e; rw [e] at h0; omega
  · change p = 3 at e; rw [e] at h0; omega
  · exact e

private def slot (a i : ℕ) : ℕ :=
  let p := (num a i).minFac
  if p = 5 then i/5 else if p = 7 then 2+i/7 else if p = 11 then 4 else
  if p = 13 then 5 else if p = 17 then 6 else 7

theorem nine (a : ℕ) (hi : 0 < a) : ∃ i < 9, 20 < (num a i).minFac := by
  by_contra! bad
  have sep (i j : ℕ) (ij : i < j) (hj : j < 9) (e : slot a i = slot a j) : False := by
    have ci := classified a i hi (bad i (by omega))
    have cj := classified a j hi (bad j hj)
    have eq : (num a i).minFac = (num a j).minFac := by
      simp only [slot] at e
      split_ifs at e <;> omega
    have d := step a i j ij eq hi
    simp only [slot, ← eq] at e
    split_ifs at e <;> omega
  have c : (range 9).card ≤ (range 8).card := by
    apply card_le_card_of_injOn (slot a)
    · intro i h
      have hi := mem_range.mp h
      apply mem_range.mpr
      simp only [slot]
      split_ifs <;> omega
    · intro i h j h' e
      rcases lt_trichotomy i j with l|l|l
      · exact (sep i j l (mem_range.mp h') e).elim
      · exact l
      · exact (sep j i l (mem_range.mp h) e.symm).elim
  simp at c

theorem choose (n : ℕ) (hn : 540000000 ≤ n) :
    ∃ h : ℕ, n ≤ 10000000*h ∧ 5000000*h ≤ n ∧
      20 < (n+h).minFac ∧ Odd ((n:ℤ)+h) := by
  let m := n + (n+9999999)/10000000
  let a := (m+4)/6
  obtain ⟨i,hi,e⟩ := nine a (by unfold a m; omega)
  refine ⟨num a i - n,?_,?_,?_,?_⟩
  · unfold num a m; omega
  · unfold num a m; omega
  · rwa [Nat.add_sub_of_le (show n ≤ num a i by unfold num a m; omega)]
  · refine ⟨3*((a:ℤ)+i),?_⟩
    unfold num a m; omega

#print axioms nine
#print axioms choose
end Queens.Rough168
