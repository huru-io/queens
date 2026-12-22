import Queens.Bounds.Arc175.Rank

namespace Queens.Arc175
open Finset Mask173
noncomputable section
variable {N m m' : ℕ} [NeZero N]
local notation "G" => ZMod N

omit [NeZero N] in
theorem selected (l : ℕ → G) (P : Pairs l m) (f : G → ℝ) (sym : ∀ z, f (-z) = f z)
    (sorted : ∀ i j, i ≤ j → j < m → f (l j) ≤ f (l i))
    (r : ℕ → G) (j : ℕ) (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i=k) :
    (∑ i ∈ range j, f (r i)) ≤ ∑ i ∈ range j, f (l i) := by
  classical
  have e (i) (hi : i ∈ range j) := P.complete (r i) (nz i hi)
  choose! v hv ev using e
  have inj : Set.InjOn v ↑(range j) := by
    intro i hi k hk eq
    apply uniq i hi k hk
    have ek := ev k hk
    rw [← eq] at ek
    rcases ev i hi with h|h <;> rcases ek with g|g
    · exact Or.inl (h.symm.trans g)
    · exact Or.inr (h.symm.trans g)
    · exact Or.inr (by rw [← g,h,neg_neg])
    · exact Or.inl (neg_inj.mp (h.symm.trans g))
  let A := (range j).image v
  let B := range j
  let w := fun i => f (l i)
  have eq : (∑ i ∈ range j, f (r i)) = ∑ i ∈ A, w i := by
    unfold A w
    rw [sum_image inj]
    apply sum_congr rfl
    intro i hi
    rcases ev i hi with h|h
    · rw [h]
    · rw [h,sym]
  have ca : #A = #B := card_image_of_injOn inj
  have same : #(A \ B) = #(B \ A) := by rw [card_sdiff,card_sdiff,ca,inter_comm]
  have le : (∑ i ∈ A \ B, w i) ≤ ∑ i ∈ B \ A, w i := by
    by_cases ne : (A \ B).Nonempty
    · obtain ⟨a,ha,maxi⟩ := (A \ B).exists_max_image w ne
      have am : a < m := by
        obtain ⟨t,ht,rfl⟩ := mem_image.mp (mem_sdiff.mp ha).1
        exact mem_range.mp (hv t ht)
      have aj : j ≤ a := le_of_not_gt (fun h => (mem_sdiff.mp ha).2 (mem_range.mpr h))
      calc
        _ ≤ ∑ _i ∈ A \ B, w a := sum_le_sum maxi
        _ = ∑ _i ∈ B \ A, w a := by rw [sum_const,sum_const,same]
        _ ≤ _ := sum_le_sum fun i hi => sorted i a
          ((mem_range.mp (mem_sdiff.mp hi).1).le.trans aj) am
    · have a : A \ B = ∅ := not_nonempty_iff_eq_empty.mp ne
      have b : B \ A = ∅ := card_eq_zero.mp (by rw [← same,a,card_empty])
      rw [a,b]
  have u := sum_sdiff (inter_subset_left (s₁:=A) (s₂:=B)) (f:=w)
  have v' := sum_sdiff (inter_subset_right (s₁:=A) (s₂:=B)) (f:=w)
  have x : A \ (A ∩ B) = A \ B := by ext z;simp
  have y : B \ (A ∩ B) = B \ A := by ext z;simp
  rw [x] at u
  rw [y] at v'
  rw [eq]
  change (∑ i ∈ A, w i) ≤ ∑ i ∈ B, w i
  linarith only [u,v',le]

theorem squares (x b : ℕ → ℝ) (j : ℕ)
    (order : ∀ i < j, x (i+1) ≤ x i) (pos : 0 ≤ x j)
    (le : ∀ k ≤ j, (∑ i ∈ range k, x i) ≤ ∑ i ∈ range k, b i) :
    (∑ i ∈ range j, 2*(x i)^2) ≤ ∑ i ∈ range j, 2*(b i)^2 := by
  let a := fun i => b i - x i
  have nn (k) (hk : k ≤ j) : 0 ≤ ∑ i ∈ range k, a i := by
    unfold a
    rw [sum_sub_distrib]
    exact sub_nonneg.mpr (le k hk)
  have paid (k) (hk : k ≤ j) :
      (∑ i ∈ range k, a i) * x k ≤ ∑ i ∈ range k, a i * x i := by
    induction k with
    | zero => simp
    | succ k ih =>
      refine le_trans (mul_le_mul_of_nonneg_left (order k hk) (nn _ hk)) ?_
      rw [sum_range_succ,sum_range_succ,add_mul]
      exact add_le_add (ih (by omega)) le_rfl
  have good := (mul_nonneg (nn j le_rfl) pos).trans (paid j le_rfl)
  have q : (∑ i ∈ range j, (2*(x i)^2 + 4*(a i * x i))) ≤ ∑ i ∈ range j, 2*(b i)^2 := by
    apply sum_le_sum
    intro i _
    unfold a
    nlinarith only [sq_nonneg (b i - x i)]
  simp only [sum_add_distrib,← mul_sum] at q ⊢
  linarith only [q,good]

def upper : ℕ → ℝ
  | 0 => 1-1915/100000
  | 1 => 1-7605/100000
  | 2 => 1-16580/100000
  | _ => 1-25200/100000

set_option maxHeartbeats 800000 in
theorem caps (S : Finset G) (l : ℕ → G) (P : Pairs l m)
    (sorted : ∀ i j, i ≤ j → j < m → nu S (l j) ≤ nu S (l i)) (hm : 10 ≤ m)
    (h1 : (∑ i ∈ range 1, nu S (l i)) ≤ (1:ℝ)-1915/100000)
    (h2 : (∑ i ∈ range 2, nu S (l i)) ≤ (2:ℝ)-9520/100000)
    (h3 : (∑ i ∈ range 3, nu S (l i)) ≤ (3:ℝ)-26100/100000)
    (h4 : (∑ i ∈ range 4, nu S (l i)) ≤ (4:ℝ)-51300/100000)
    (r : ℕ → G) (R : Pairs r m') (hr : 10 ≤ m') :
    (∑ i ∈ range 1, 2*(nu S (r i))^2) ≤ 384826689/200000000 ∧
    (∑ i ∈ range 2, 2*(nu S (r i))^2) ≤ 72630013/20000000 ∧
    (∑ i ∈ range 3, 2*(nu S (r i))^2) ≤ 502327993/100000000 ∧
    (∑ i ∈ range 4, 2*(nu S (r i))^2) ≤ 614228793/100000000 := by
  let x := fun i => nu S (l i)
  have nonneg (a : G) : 0 ≤ nu S a := by unfold nu; positivity
  have le (k : ℕ) (hk : k ≤ 4) : (∑ i ∈ range k, x i) ≤ ∑ i ∈ range k, upper i := by
    unfold x
    interval_cases k
    · simp
    · exact h1.trans (by norm_num [sum_range_succ,upper])
    · exact h2.trans (by norm_num [sum_range_succ,upper])
    · exact h3.trans (by norm_num [sum_range_succ,upper])
    · exact h4.trans (by norm_num [sum_range_succ,upper])
  have bound (j : ℕ) (hj : j ≤ 4) :
      (∑ i ∈ range j, 2*(nu S (r i))^2) ≤ ∑ i ∈ range j, 2*(upper i)^2 := by
    have sub : range j ⊆ range m' := range_mono (by omega)
    refine (selected l P (fun a => 2*(nu S a)^2) ?_ ?_ r j
      (fun i h => R.nz i (sub h))
      (fun i h k e => R.unique i (sub h) k (sub e))).trans ?_
    · intro z
      simp only [nu,Mask173.reflect,Complex.norm_conj]
    · intro i u iu uh
      exact mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (nonneg _) (sorted i u iu uh) 2) (by norm_num)
    · exact squares x upper j (fun i hi => sorted i (i+1) (by omega) (by omega))
        (nonneg _) (fun k hk => le k (by omega))
  exact ⟨(bound 1 (by decide)).trans (by norm_num [sum_range_succ,upper]),
    (bound 2 (by decide)).trans (by norm_num [sum_range_succ,upper]),
    (bound 3 (by decide)).trans (by norm_num [sum_range_succ,upper]),
    (bound 4 (by decide)).trans (by norm_num [sum_range_succ,upper])⟩

#print axioms selected
#print axioms squares
#print axioms caps
end
end Queens.Arc175
