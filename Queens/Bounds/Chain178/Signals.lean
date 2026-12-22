import Queens.Bounds.Tight177.Final
namespace Queens.Chain178
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

structure Profile (u : ℕ → ℝ) : Prop where
  bound : ∀ i, 0 ≤ u i ∧ u i ≤ 1
  mass : ∑ i ∈ range 8, u (i+1)^4 ≤ 2472564/1000000
  edge : ∀ i j r : ℕ, i+j=r ∨ i+r=j → ∀ x y : ℝ, 0 ≤ x → 0 ≤ y →
    2*x*u i + 2*y*u j ≤ 1+x^2+y^2 + 2*x*y*u r

theorem sample (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N) (a : G) (ha : a ≠ 0) :
    Profile (fun i => nu S ((i:G)*a)) := by
  have weak : 1000 < N.minFac := by omega
  have pos : 0 < #S := by have := NeZero.pos N; omega
  obtain ⟨m,l,P,sorted⟩ := Signal175.orderMask S
  have hm := (Orbit171.enumeration (m:=m) weak l P.nz P.complete P.unique).1
  have sym (z : G) : nu S (-z) = nu S z := by simp only [nu,Mask173.reflect,Complex.norm_conj]
  constructor
  · intro i
    refine ⟨div_nonneg (norm_nonneg _) (Nat.cast_nonneg _), (Arc175.nu_le S pos _).trans ?_⟩
    rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  · have upper := (Tight177.rounded (Arc175.unit weak) l P S rough dense small).2
    refine le_trans (Arc175.selected l P (fun k => nu S k ^ 4) (fun k => by rw [sym])
      (fun i j ij hj => pow_le_pow_left₀ (by unfold nu; positivity) (sorted i j ij hj) 4)
      (fun i => ((i+1 : ℕ):G)*a) 8 ?_ ?_) ?_
    · intro i hi
      exact Orbit171.uncancelled weak (Nat.succ_pos i) (by have := mem_range.mp hi; omega) ha
    · intro i hi j hj eq
      have := mem_range.mp hi
      have := mem_range.mp hj
      have sep (u v : ℕ) (lt : u < v) (hv : v < 8)
          (e : ((v+1:ℕ):G)*a = ((u+1:ℕ):G)*a) : False := by
        apply Orbit171.uncancelled weak (d:=v+1-(u+1)) (by omega) (by omega) ha
        rw [Nat.cast_sub (by omega),sub_mul,e,sub_self]
      rcases eq with e|e
      · rcases lt_trichotomy i j with h|h|h
        · exact (sep i j h (by omega) e.symm).elim
        · exact h
        · exact (sep j i h (by omega) e).elim
      · exfalso
        apply Orbit171.uncancelled weak (d:=i+1+(j+1)) (by omega) (by omega) ha
        rw [Nat.cast_add,add_mul,e,neg_add_cancel]
    · exact (sum_le_sum_of_subset_of_nonneg (range_mono (show 8 ≤ m by omega))
        (fun _ _ _ => by positivity)).trans upper
  · intro i j r h x y hx hy
    rcases h with e|e
    · simpa only [← e,Nat.cast_add,add_mul] using
        Signal175.signal S pos ((i:G)*a) ((j:G)*a) x y hx hy
    · have g := Signal175.signal S pos (-((i:G)*a)) ((j:G)*a) x y hx hy
      rw [sym,show -((i:G)*a)+(j:G)*a = (r:G)*a by rw [← e,Nat.cast_add];ring] at g
      exact g

#print axioms sample
end
end Queens.Chain178
