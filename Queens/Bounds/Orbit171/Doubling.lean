import Mathlib.Data.ZMod.Basic
import Queens.Bounds.Fourier171.Gaps

/-! For `N.minFac > 1000`, a ranking of at least ten nonzero opposite-frequency
pairs has no doubling-invariant prefix of length one through nine. -/
namespace Queens.Orbit171
open Finset

variable {N m : ℕ}
local notation "G" => ZMod N

def Signed (a b : G) : Prop := a = b ∨ a = -b

theorem Signed.trans {a b c : G} (h : Signed a b) (k : Signed b c) : Signed a c := by
  rcases h with rfl|rfl <;> rcases k with rfl|rfl <;> simp [Signed]

theorem Signed.symm {a b : G} (h : Signed a b) : Signed b a := by
  rcases h with rfl|rfl <;> simp [Signed]

theorem Signed.mul {a b : G} (h : Signed a b) (c : G) : Signed (c*a) (c*b) := by
  rcases h with rfl|rfl <;> simp [Signed]

/-- There is no primality assumption on the group size or the frequency. -/
theorem small_unit (rough : 1000 < N.minFac) {d : ℕ} (pos : 0 < d) (le : d ≤ 1000) :
    IsUnit (d : G) := by
  rw [ZMod.isUnit_iff_coprime, Nat.coprime_iff_gcd_eq_one]
  have hp := Nat.gcd_pos_of_pos_left N pos
  have hl := Nat.gcd_le_left N pos
  by_contra ne
  have := Nat.minFac_le_of_dvd (show 2 ≤ d.gcd N by omega) (Nat.gcd_dvd_right d N)
  omega

theorem uncancelled (rough : 1000 < N.minFac) {d : ℕ} (pos : 0 < d) (le : d ≤ 1000)
    {a : G} (ha : a ≠ 0) : (d : G)*a ≠ 0 := by
  intro e
  exact ha ((small_unit rough pos le).mul_right_inj.mp (by rw [e, mul_zero]))

/-- For nonzero a and `N.minFac > 1000`, the ten residues `2^i a` for `0 ≤ i < 10`
are distinct up to sign. The largest sum is 512 + 256. -/
theorem separate (rough : 1000 < N.minFac) {a : G} (ha : a ≠ 0)
    {i j : ℕ} (h : i < j) (hj : j < 10) : ¬ Signed (2^j*a) (2^i*a) := by
  have lt := Nat.pow_lt_pow_right (a:=2) (by decide) h
  have hi : 2^i ≤ 256 := Nat.pow_le_pow_right (n:=2) (by decide) (show i ≤ 8 by omega)
  have hj' : 2^j ≤ 512 := Nat.pow_le_pow_right (n:=2) (by decide) (show j ≤ 9 by omega)
  have positive : 0 < (2:ℕ)^i := Nat.pow_pos (by decide)
  rintro (e|e)
  · apply uncancelled rough (d:=2^j-2^i) (Nat.sub_pos_of_lt lt) (le_trans (Nat.sub_le _ _) (by omega)) ha
    rw [Nat.cast_sub lt.le, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, sub_mul, e, sub_self]
  · apply uncancelled rough (d:=2^j+2^i) (by omega) (by omega) ha
    rw [Nat.cast_add, Nat.cast_pow, Nat.cast_pow, Nat.cast_ofNat, add_mul, e, neg_add_cancel]

/-- When `N.minFac > 1000`, a set of ranks closed under signed doubling and
containing a nonzero label has at least ten entries.
No permutation, distinctness of labels or completeness of their enumeration is used. -/
theorem large_closed (rough : 1000 < N.minFac) (label : ℕ → G) (p : ℕ → ℕ)
    (S : Finset ℕ) (i : ℕ) (hi : i ∈ S) (nz : label i ≠ 0)
    (maps : ∀ r ∈ S, p r ∈ S)
    (step : ∀ r ∈ S, Signed (label (p r)) (2*label r)) : 10 ≤ S.card := by
  let walk := fun j : ℕ => p^[j] i
  have track (j : ℕ) : walk j ∈ S ∧ Signed (label (walk j)) (2^j*label i) := by
    induction j with
    | zero => exact ⟨hi, Or.inl (by simp [walk])⟩
    | succ j ih =>
      rw [show walk (j+1) = p (walk j) from Function.iterate_succ_apply' p j i,
        pow_succ', mul_assoc]
      exact ⟨maps _ ih.1, (step _ ih.1).trans (ih.2.mul 2)⟩
  have distinct (j k : ℕ) (lt : j < k) (hk : k ∈ range 10) : walk j ≠ walk k := by
    intro eq
    have e := (track j).2
    rw [eq] at e
    exact separate rough nz lt (mem_range.mp hk) ((track k).2.symm.trans e)
  have inj : Set.InjOn walk ↑(range 10) := by
    intro j hj k hk eq
    rcases lt_trichotomy j k with h|h|h
    · exact False.elim (distinct _ _ h hk eq)
    · exact h
    · exact False.elim (distinct _ _ h hj eq.symm)
  simpa using card_le_card_of_injOn (s:=range 10) (t:=S) walk (fun j _ => (track j).1) inj

theorem open_prefix (rough : 1000 < N.minFac) (label : ℕ → G) (p : ℕ → ℕ)
    (hm : 10 ≤ m) (nz : ∀ r ∈ range m, label r ≠ 0)
    (step : ∀ r ∈ range m, Signed (label (p r)) (2*label r)) :
    ∀ j < 9, (range (j+1)).image p ≠ range (j+1) := by
  intro j hj closed
  have sub : range (j+1) ⊆ range m := range_mono (by omega)
  have big := large_closed rough label p (range (j+1)) 0 (by simp) (nz 0 (by simp;omega))
    (fun r hr => closed ▸ mem_image_of_mem p hr) (fun r hr => step r (sub hr))
  rw [card_range] at big
  omega

theorem crossings (rough : 1000 < N.minFac) (label : ℕ → G) (p : ℕ → ℕ)
    (hm : 10 ≤ m) (nz : ∀ r ∈ range m, label r ≠ 0)
    (perm : Set.InjOn p ↑(range m)) (onto : (range m).image p = range m)
    (step : ∀ r ∈ range m, Signed (label (p r)) (2*label r)) :
    Fourier171.Crossings m p :=
  Fourier171.of_permutation hm perm onto (open_prefix rough label p hm nz step)

#print axioms small_unit
#print axioms separate
#print axioms large_closed
#print axioms open_prefix
#print axioms crossings
end Queens.Orbit171
