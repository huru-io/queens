import Queens.Bounds.Short183.Four
namespace Queens.Short183.Triple
open Finset Mask173
variable {N : ℕ}
local notation "G" => ZMod N

def lab : ℕ → Vec
  | 0 => (1,0,0,0)
  | 1 => (0,1,0,0)
  | 2 => (0,0,1,0)
  | 3 => (2,0,0,0)
  | 4 => (0,2,0,0)
  | 5 => (0,0,2,0)
  | 6 => (1,1,0,0)
  | 7 => (1,-1,0,0)
  | 8 => (1,0,1,0)
  | 9 => (1,0,-1,0)
  | 10 => (0,1,1,0)
  | _ => (0,1,-1,0)
set_option maxHeartbeats 6000000 in
theorem checkLab : ∀ i : Fin 12, (lab i).2.2.2 = 0 ∧ lab i ≠ 0 ∧ size (lab i) ≤ 2 ∧
    ∀ j : Fin 12, lab i = lab j ∨ lab i = -lab j → i=j := by decide +kernel

theorem sep (a b c d : G)
    (free : ∀ v : Vec, v.2.2.2 = 0 → v ≠ 0 → size v ≤ 4 → val a b c d v ≠ 0) :
    (∀ i ∈ range 12, val a b c d (lab i) ≠ 0) ∧
    ∀ i ∈ range 12, ∀ j ∈ range 12, val a b c d (lab i) = val a b c d (lab j) ∨
      val a b c d (lab i) = -val a b c d (lab j) → i=j := by
  constructor
  · intro i hi
    have h := checkLab ⟨i,mem_range.mp hi⟩
    exact free _ h.1 h.2.1 (h.2.2.1.trans (by decide))
  intro i hi j hj e
  have p := checkLab ⟨i,mem_range.mp hi⟩
  have q := checkLab ⟨j,mem_range.mp hj⟩
  have same (h : lab i = lab j ∨ lab i = -lab j) : i=j :=
    congrArg Fin.val (p.2.2.2 ⟨j,mem_range.mp hj⟩ h)
  have small (x y : Vec) (hx : size x ≤ 2) (hy : size y ≤ 2) : size (x-y) ≤ 4 ∧ size (x+y) ≤ 4 := by
    have plus (z : Vec) (hz : size z ≤ 2) : size (x+z) ≤ 4 := by
      unfold size at hx hz ⊢
      simp only [Prod.fst_add,Prod.snd_add]
      have e := Int.natAbs_add_le x.1 z.1
      have f := Int.natAbs_add_le x.2.1 z.2.1
      have g := Int.natAbs_add_le x.2.2.1 z.2.2.1
      have h := Int.natAbs_add_le x.2.2.2 z.2.2.2
      exact le_trans (add_le_add (add_le_add (add_le_add e f) g) h) (by omega)
    rw [sub_eq_add_neg]
    exact ⟨plus (-y) (by simpa [size] using hy),plus y hy⟩
  have e1 : (lab i).2.2.2 = 0 := p.1
  have e2 : (lab j).2.2.2 = 0 := q.1
  by_contra ne
  rcases e with e|e
  · apply free (lab i - lab j) (by simp [e1,e2]) (fun h => ne (same (.inl (sub_eq_zero.mp h)))) (small _ _ p.2.2.1 q.2.2.1).1
    rw [show val a b c d (lab i - lab j) = val a b c d (lab i) - val a b c d (lab j) by
      simp [val]; ring,e,sub_self]
  · apply free (lab i + lab j) (by simp [e1,e2]) (fun h => ne (same (.inr (eq_neg_of_add_eq_zero_left h)))) (small _ _ p.2.2.1 q.2.2.1).2
    rw [show val a b c d (lab i + lab j) = val a b c d (lab i) + val a b c d (lab j) by
      simp [val]; ring,e,neg_add_cancel]

noncomputable section
variable [NeZero N]
theorem selected (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (r : ℕ → G)
    (nz : ∀ i ∈ range 12, r i ≠ 0)
    (uniq : ∀ i ∈ range 12, ∀ j ∈ range 12, r i = r j ∨ r i = -r j → i=j) :
    (∑ i ∈ range 12, 2*(nu S (r i))^2) ≤ 7917681/1000000 := by
  have weak : 1000 < N.minFac := by omega
  obtain ⟨m,l,P,sorted⟩ := Signal175.orderMask S
  have count := Mask173.pairSum (Arc175.unit weak) l P (fun _ => 1) (fun _ => rfl)
  rw [sum_const,card_erase_of_mem (mem_univ _),card_univ,ZMod.card,sum_const,card_range] at count
  simp only [nsmul_eq_mul,mul_one] at count
  have hn := Nat.le_of_dvd (NeZero.pos N) (Nat.minFac_dvd N)
  have count' : N-1 = 2*m := by exact_mod_cast count
  have hm : 12 ≤ m := by omega
  have sym (z : G) : nu S (-z) = nu S z := by simp only [nu,Mask173.reflect,Complex.norm_conj]
  refine (Arc175.selected l P (fun k => 2*nu S k ^ 2) (fun k => by rw [sym])
    (fun i j ij hj => mul_le_mul_of_nonneg_left
      (pow_le_pow_left₀ (by unfold nu; positivity) (sorted i j ij hj) 2) (by norm_num))
    r 12 nz uniq).trans ?_
  exact (sum_le_sum_of_subset_of_nonneg (range_mono hm)
    (fun _ _ _ => by positivity)).trans ((Tight177.second (Arc175.unit weak) l P S dense).trans (by norm_num))

theorem gram (S : Finset G) (pos : 0 < #S) (r : ℕ → G) :
    (∑ i ∈ range 3, 2*(43/100)*nu S (r i)) ≤ 1 +
      ∑ i ∈ range 3, ∑ j ∈ range 3, (43/100)*(43/100)*
        ((nu S (r i+r j) + nu S (r i-r j))/2) := by
  have p : (0:ℝ) < #S := by exact_mod_cast pos
  have t := (div_le_div_iff_of_pos_right p).mpr
    (Gram181.simultaneous S (range 3) r (fun _ => 43/100) (by intros; norm_num))
  rw [add_div,div_self p.ne'] at t
  simp_rw [nu,← add_div,div_right_comm _ (#S:ℝ) (2:ℝ),← mul_div_assoc,← Finset.sum_div]
  simpa only [← mul_div_assoc,← Finset.sum_div] using t

set_option maxHeartbeats 4000000 in
theorem relation (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (a b c : G)
    (large : 2311/1000 ≤ nu S a + nu S b + nu S c) :
    ∃ v : Vec, v.2.2.2 = 0 ∧ v ≠ 0 ∧ size v ≤ 4 ∧ val a b c 0 v = 0 := by
  by_contra! free
  have pos : 0 < #S := by have := NeZero.pos N; omega
  obtain ⟨nz,uniq⟩ := sep a b c 0 free
  let r := fun i => val a b c 0 (lab i)
  have h := selected rough S dense r nz uniq
  have g := gram S pos r
  have zero : nu S 0 = 1 := by rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  have rev (x y : G) : nu S (x-y) = nu S (y-x) := by
    rw [← neg_sub,nu,Mask173.reflect,Complex.norm_conj]
    rfl
  have t : ∑ i ∈ range 12, (nu S (r i) - (if i < 3 then 77/100 else if i < 6 then 284/1000 else 568/1000))^2 ≥ 0 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  norm_num [r,val,lab,sum_range_succ,zero,two_mul,sub_eq_add_neg] at g h t
  have flip (x y : G) : nu S (x + -y) = nu S (y + -x) := by
    simpa only [sub_eq_add_neg] using rev x y
  simp only [flip b a,flip c a,flip c b,
    add_comm b a,add_comm c a,add_comm c b] at g
  linarith only [g,h,t,large]

#print axioms selected
#print axioms gram
#print axioms relation
end
end Queens.Short183.Triple
