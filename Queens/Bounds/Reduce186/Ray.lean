import Queens.Bounds.Chain178.Clip
import Queens.Bounds.Reduce186.Eliminate

namespace Queens.Reduce186
open Finset Mask173 Chain178
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def Ray (a b : G) : Prop :=
  ∃ p q : ℤ, p ≠ 0 ∧ q ≠ 0 ∧ p.natAbs + 2*q.natAbs ≤ 40 ∧ (q:G)*b = (p:G)*a

/-- Still a hypothesis. The two external polynomial certificates are not Lean proofs. -/
def Tests (S : Finset G) : Prop :=
  ∀ a b : G, a ≠ 0 → b ≠ 0 → 682/1000 < nu S b → ¬Ray a b →
    nu S a ≤ 941/1000 ∧ nu S (2*a) ≤ 941/1000 ∧
    nu S a + nu S (2*a) ≤ 16290/10000

def cost (S : Finset G) (a : G) : ℝ := c (nu S a)+c (nu S (2*a))

def target : ℕ → ℝ
  | 1 => 101262/1000000
  | 2 => 418964/1000000
  | 3 => 816491/1000000
  | 4 => 1313961/1000000
  | 5 => 1807602/1000000
  | _ => 0

theorem line_bound (j : ℕ) : target j ≤ j * (3616/10000 : ℝ) := by
  unfold target
  split <;> norm_num

theorem heavy (S Y : Finset G) (fail : ∑ a ∈ Y, cost S a < target (#Y)) :
    ∃ a ∈ Y, cost S a < 3616/10000 := by
  by_contra! far
  have h := sum_le_sum far
  rw [sum_const,nsmul_eq_mul] at h
  exact fail.not_ge ((line_bound _).trans h)

theorem force (S : Finset G) (input : Tests S) (a b : G)
    (nz : a ≠ 0) (ne : b ≠ 0) (large : 682/1000 < nu S b)
    (cheap : cost S a < 3616/10000) : Ray a b := by
  by_contra off
  obtain ⟨p,q,r⟩ := input a b nz ne large off
  unfold cost c at cheap
  rw [min_def,min_def] at cheap
  split at cheap <;> split at cheap <;> linarith

omit [NeZero N] in
theorem ray_count (rough : 10000 < N.minFac) (X : Finset G) (a : G)
    (cov : ∀ b ∈ X, Ray a b) : #X ≤ 81*81 := by
  classical
  unfold Ray at cov
  choose! p q np nq sm eq using cov
  let D := Icc (-40:ℤ) 40
  have card : #D = 81 := by norm_num [D,Int.card_Icc]
  rw [← card,← card_product]
  apply card_le_card_of_injOn (fun b => (p b,q b))
  · intro b hb
    have h := sm b hb
    change (p b,q b) ∈ D ×ˢ D
    simp only [D,mem_product,mem_Icc]
    omega
  · intro b hb c hc same
    change (p b,q b) = (p c,q c) at same
    simp only [Prod.mk.injEq] at same
    have he := eq b hb
    rw [same.1,same.2] at he
    have sz := sm c hc
    exact (coeff_unit rough _ (nq c hc) (by omega)).mul_right_inj.mp (he.trans (eq c hc).symm)

set_option exponentiation.threshold 7000 in
/-- All active supports on X admitting an edge with saving above .2744
starting in Y. The analytic upper bounds are explicit inputs. -/
theorem linear (rough : 10000 < N.minFac) (X Y : Finset G) (nx : 0 ∉ X) (ny : 0 ∉ Y) :
    ∃ F : Finset (Finset G), #F ≤ #Y * 2^(81*81 : ℕ) ∧
      ∀ S : Finset G, Tests S → (∃ a ∈ Y, cost S a < 3616/10000) →
        X.filter (fun b => 682/1000 < nu S b) ∈ F := by
  classical
  let C := fun a => X.filter (Ray a)
  refine ⟨Y.biUnion (fun a => (C a).powerset),?_,?_⟩
  · calc
      _ ≤ ∑ a ∈ Y, #((C a).powerset) := card_biUnion_le
      _ ≤ ∑ _a ∈ Y, 2^(81*81 : ℕ) := by
        refine sum_le_sum (fun a _ => ?_)
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (ray_count rough (C a) a (fun _ h => (mem_filter.mp h).2))
      _ = _ := by rw [sum_const,smul_eq_mul]
  rintro S test ⟨a,ma,cheap⟩
  have na : a ≠ 0 := by intro e;subst a;exact ny ma
  refine mem_biUnion.mpr ⟨a,ma,mem_powerset.mpr ?_⟩
  intro b hb
  obtain ⟨mb,high⟩ := mem_filter.mp hb
  have nb : b ≠ 0 := by intro e;subst b;exact nx mb
  exact mem_filter.mpr ⟨mb,force S test a b na nb high cheap⟩

#print axioms heavy
#print axioms force
#print axioms linear
end
end Queens.Reduce186
