import Queens.Bounds.Reprice192.Inputs
import Queens.Bounds.Gram181.Joint

namespace Queens.Raw201
open Finset Mask173
open Tight177 (cap s)
noncomputable section
variable {N t : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Outward-rounded square root through size ten, tangent after ten. -/
def upper : ℕ → ℝ
  | 7 => 5260784589774/1000000000000
  | 8 => 5624015291587/1000000000000
  | 9 => 5965169025267/1000000000000
  | j => (6287840249243/1000000000000)*(1+(j:ℝ)/10)/2

def J (j : ℕ) : ℝ := if j ≤ 6 then Gram181.J j else s j + j - upper j

omit [NeZero N] in
theorem changePairs (r : ℕ → G) (P : Pairs r t) (u v : G) (inv : u*v=1) :
    Pairs (fun i => u*r i) t := by
  have left (a : G) : v*(u*a) = a := by rw [← mul_assoc,mul_comm v,inv,one_mul]
  have right (a : G) : u*(v*a) = a := by rw [← mul_assoc,inv,one_mul]
  constructor
  · intro i hi e
    exact P.nz i hi (by rw [← left (r i),e,mul_zero])
  · intro a ha
    have hn : v*a ≠ 0 := fun e => ha (by rw [← right a,e,mul_zero])
    obtain ⟨i,hi,e|e⟩ := P.complete _ hn
    · exact ⟨i,hi,.inl (by rw [e,right])⟩
    · exact ⟨i,hi,.inr (by rw [e,mul_neg,right])⟩
  · intro i hi k hk e
    apply P.unique i hi k hk
    rcases e with e|e
    · exact .inl (by rw [← left (r i),e,left])
    · exact .inr (by rw [← left (r i),e,mul_neg,left])

theorem linear (j : ℕ) (f : ℕ → ℝ) (large : 7 ≤ j)
    (mass : (∑ i ∈ range j, 2*(f i)^2) ≤ 7907387/1000000) :
    (∑ i ∈ range j, f i) ≤ upper j := by
  have sq (z : ℝ) : 0 ≤ (∑ i ∈ range j, (f i)^2) -
      2*z*(∑ i ∈ range j, f i) + j*z^2 := by
    have h : 0 ≤ ∑ i ∈ range j, (f i - z)^2 := sum_nonneg fun _ _ => sq_nonneg _
    simp only [sub_sq, sum_add_distrib,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,
      show ∀ i, 2*f i*z = 2*z*f i from fun i => by ring,← mul_sum] at h
    exact h
  rw [← mul_sum] at mass
  by_cases last : 10 ≤ j
  · obtain ⟨i,rfl⟩ : ∃ i : ℕ, j = i+10 := ⟨j-10,by omega⟩
    simp only [upper]
    linarith only [mass,sq (6287840249243/10000000000000)]
  interval_cases j
  · rw [upper]; linarith only [mass,sq (5260784589774/7000000000000)]
  · rw [upper]; linarith only [mass,sq (5624015291587/8000000000000)]
  · rw [upper]; linarith only [mass,sq (5965169025267/9000000000000)]

theorem raw (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 561332*N ≤ 5000001*#S) (r : ℕ → G) (P : Pairs r t)
    (j : ℕ) (hj : j ≤ t) (large : 7 ≤ j) :
    (j:ℝ) - upper j ≤ ∑ i ∈ range j, min (1-nu S (r i)) 1 := by
  have a := Reprice192.second (Arc175.unit (by omega : 1000 < N.minFac)) r P S dense
  have b := linear j (fun i => nu S (r i)) large
    ((sum_le_sum_of_subset_of_nonneg (range_mono hj)
      (fun _ _ _ => by positivity)).trans (a.trans (by norm_num)))
  have e (i : ℕ) : min (1-nu S (r i)) 1 = 1-nu S (r i) :=
    min_eq_left (sub_le_self _ (by unfold nu; positivity))
  simp only [e,sum_sub_distrib,sum_const,card_range,nsmul_eq_mul,mul_one]
  linarith only [b]

theorem joint (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 561332*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (r : ℕ → G) (P : Pairs r t) (j : ℕ) (hj : j ≤ t) (h : G) (inv : 2*h=1) :
    J j ≤ ∑ i ∈ range j, (min (1-nu S (r i)) cap + min (1-nu S (2*r i)) 1) := by
  have old : 560684*N ≤ 5000001*#S := by omega
  have nz := fun i (hi : i ∈ range j) => P.nz i (range_mono hj hi)
  have uniq := fun i (hi : i ∈ range j) k (hk : k ∈ range j) =>
    P.unique i (range_mono hj hi) k (range_mono hj hk)
  unfold J
  split
  · refine (Gram181.joint rough S old small j r nz uniq).trans ?_
    exact sum_le_sum fun _ _ => add_le_add le_rfl
      (min_le_min le_rfl (show cap ≤ 1 by norm_num [cap]))
  · rw [sum_add_distrib,add_sub_assoc]
    exact add_le_add (Tight177.cost rough S old small j r nz uniq)
      (raw rough S dense _ (changePairs r P 2 h inv) j hj (by omega))

theorem halfPay (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 561332*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (r : ℕ → G) (P : Pairs r t) (j : ℕ) (hj : j ≤ t) (h : G) (inv : 2*h=1) :
    J j ≤ ∑ i ∈ range j, (min (1-nu S (r i)) 1 + min (1-nu S (h*r i)) cap) := by
  have q (x : G) : 2*(h*x)=x := by rw [← mul_assoc,inv,one_mul]
  refine (joint rough S dense small _ (changePairs r P h 2 (by rw [mul_comm,inv])) j hj h inv).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [q,add_comm]

#print axioms changePairs
#print axioms linear
#print axioms raw
#print axioms joint
#print axioms halfPay
end
end Queens.Raw201
