import Queens.Bounds.Audit168.Limit
import Mathlib.Data.Nat.Prime.Basic
import Mathlib.Data.Nat.Factorial.Basic

namespace Queens.Reflect174

theorem pad_by (p : ℕ) (pos : 0 < p) (dv : ∀ d : ℕ, 0 < d → d ≤ 10000 → d ∣ p)
    (n : ℕ) (hn : 10000000*(p+2) ≤ n) :
    ∃ h : ℕ, n ≤ 10000000*h ∧ 5000000*h ≤ n ∧
      10000 < (n+h).minFac ∧ Odd ((n:ℤ)+h) := by
  let m := n + (n+9999999)/10000000
  let q := p*(m/p)+p
  have add := Nat.mod_add_div m p
  have lo : m ≤ q := by unfold q; have := Nat.mod_lt m pos; omega
  have hi : q ≤ m+p := by unfold q; omega
  have d : p ∣ q := Nat.dvd_add (Nat.dvd_mul_right _ _) (dvd_refl _)
  have eq : n + (q+1-n) = q+1 := by unfold m at lo; omega
  refine ⟨q+1-n,?_,?_,?_,?_⟩
  · unfold m at lo;omega
  · unfold m at hi;omega
  · rw [eq]
    by_contra! small
    have hp := Nat.minFac_prime (show q+1 ≠ 1 by unfold m at lo;omega)
    have a := (dv _ hp.pos small).trans d
    exact hp.ne_one (Nat.dvd_one.mp ((Nat.dvd_add_iff_right a).mpr (Nat.minFac_dvd _)))
  · obtain ⟨v,hv⟩ := (dv 2 (by decide) (by decide)).trans d
    exact ⟨v,by omega⟩

theorem padding :
    ∃ L : ℕ, ∀ n : ℕ, L ≤ n → 0 < n ∧
      ∃ h : ℕ, n ≤ 10000000*h ∧ 5000000*h ≤ n ∧
        10000 < (n+h).minFac ∧ Odd ((n:ℤ)+h) := by
  have aux (p : ℕ) (hp : 0 < p) (d : ∀ i : ℕ, 0 < i → i ≤ 10000 → i ∣ p) :
      ∃ L : ℕ, ∀ n : ℕ, L ≤ n → 0 < n ∧
        ∃ h : ℕ, n ≤ 10000000*h ∧ 5000000*h ≤ n ∧
          10000 < (n+h).minFac ∧ Odd ((n:ℤ)+h) :=
    ⟨10000000*(p+2),fun n hn => ⟨by omega,pad_by p hp d n hn⟩⟩
  exact aux (Nat.factorial 10000) (Nat.factorial_pos _) (fun _ h q => Nat.dvd_factorial h q)

#print axioms padding
end Queens.Reflect174
