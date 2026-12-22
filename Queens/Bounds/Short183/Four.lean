import Queens.Bounds.Short183.Labels

namespace Queens.Short183
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem selected (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (r : ℕ → G)
    (nz : ∀ i ∈ range 20, r i ≠ 0)
    (uniq : ∀ i ∈ range 20, ∀ j ∈ range 20, r i = r j ∨ r i = -r j → i=j) :
    (∑ i ∈ range 20, 2*(nu S (r i))^2) ≤ 7917681/1000000 := by
  have weak : 1000 < N.minFac := by omega
  obtain ⟨m,l,P,sorted⟩ := Signal175.orderMask S
  have count := Mask173.pairSum (Arc175.unit weak) l P (fun _ => 1) (fun _ => rfl)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,sum_const,card_range] at count
  simp only [nsmul_eq_mul,mul_one] at count
  have hn := Nat.le_of_dvd (NeZero.pos N) (Nat.minFac_dvd N)
  have count' : N-1 = 2*m := by exact_mod_cast count
  have hm : 20 ≤ m := by omega
  have sym (z : G) : nu S (-z) = nu S z := by simp only [nu,Mask173.reflect,Complex.norm_conj]
  refine (Arc175.selected l P (fun k => 2*nu S k ^ 2) (fun k => by rw [sym])
    (fun i j ij hj => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold nu; positivity) (sorted i j ij hj) 2) (by norm_num))
    r 20 nz uniq).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun _ _ _ => by positivity)).trans ((Tight177.second (Arc175.unit weak) l P S dense).trans (by norm_num))

theorem gram (S : Finset G) (pos : 0 < #S) (r : ℕ → G) :
    (∑ i ∈ range 4, 2*(3/8)*nu S (r i)) ≤ 1 +
      ∑ i ∈ range 4, ∑ j ∈ range 4, (3/8)*(3/8)*
        ((nu S (r i+r j) + nu S (r i-r j))/2) := by
  have p : (0:ℝ) < #S := by exact_mod_cast pos
  have t := (div_le_div_iff_of_pos_right p).mpr
    (Gram181.simultaneous S (range 4) r (fun _ => 3/8) (by intros; norm_num))
  rw [add_div,div_self p.ne'] at t
  simp_rw [nu,← add_div,div_right_comm _ (#S:ℝ) (2:ℝ),← mul_div_assoc,← Finset.sum_div]
  simpa only [← mul_div_assoc,← Finset.sum_div] using t

set_option maxHeartbeats 4000000 in
theorem relation (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (a b c d : G)
    (ha : 682/1000 ≤ nu S a) (hb : 682/1000 ≤ nu S b)
    (hc : 682/1000 ≤ nu S c) (hd : 682/1000 ≤ nu S d) :
    ∃ v : Vec, v ≠ 0 ∧ size v ≤ 4 ∧ val a b c d v = 0 := by
  by_contra! free
  have pos : 0 < #S := by have := NeZero.pos N; omega
  obtain ⟨nz,uniq⟩ := sep a b c d free
  let r := fun i => val a b c d (lab i)
  have h := selected rough S dense r nz uniq
  have g := gram S pos r
  have zero : nu S 0 = 1 := by rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  have rev (x y : G) : nu S (x-y) = nu S (y-x) := by
    rw [← neg_sub,nu,Mask173.reflect,Complex.norm_conj]
    rfl
  have t : ∑ i ∈ range 20, (nu S (r i) - (if i < 4 then 682/1000 else if i < 8 then 1/5 else 2/5))^2 ≥ 0 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  norm_num [r,val,lab,sum_range_succ,zero,two_mul,sub_eq_add_neg] at g h t
  have flip (x y : G) : nu S (x + -y) = nu S (y + -x) := by
    simpa only [sub_eq_add_neg] using rev x y
  simp only [flip b a,flip c a,flip c b,flip d a,flip d b,flip d c,
    add_comm b a,add_comm c a,add_comm c b,add_comm d a,add_comm d b,add_comm d c] at g
  linarith only [g,h,t,ha,hb,hc,hd]

#print axioms selected
#print axioms gram
#print axioms relation
end
end Queens.Short183
