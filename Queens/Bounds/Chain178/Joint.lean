import Queens.Bounds.Chain178.Clip
namespace Queens.Chain178
open Finset Mask173
open Tight177 (s)
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def J (j : ℕ) : ℝ :=
  if j = 2 then 3588/10000 else if j = 3 then 75/100 else Joint177.bill s j

theorem joint (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (j : ℕ) (r : ℕ → G) (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) :
    J j ≤ ∑ i ∈ range j, (c (nu S (r i))+c (nu S (2*r i))) := by
  have weak : 1000 < N.minFac := by omega
  let d := fun a => c (nu S a)
  have sym (a : G) : d (-a) = d a := by simp only [d,nu,Mask173.reflect,Complex.norm_conj]
  have cost := Tight177.cost rough S dense small
  have one (a : G) (ha : a ≠ 0) : 195/10000 ≤ d a := by
    have t := cost 1 (fun _ => a) (fun _ _ => ha) (by simp)
    norm_num [s,sum_range_succ] at t
    unfold d c
    exact le_min (by linarith only [t]) (by norm_num)
  have two (a : G) (ha : a ≠ 0) : 97/1000 ≤ d a + d (2*a) := by
    have t := Joint177.paid weak d s cost 1 (fun _ => a) (fun _ _ => ha) (by simp)
    norm_num [Joint177.bill,s,sum_range_succ] at t
    exact t
  have dn (a : G) (ha : a ≠ 0) : 2*a ≠ 0 := fun e =>
    ha ((Arc175.unit weak).mul_right_inj.mp (by rw [e,mul_zero]))
  have both (a : G) (ha : a ≠ 0) :
      3588/10000 ≤ d a + 2*d (2*a) + d (2*(2*a)) ∧
      75/100 ≤ d a + 2*d (2*a) + 2*d (2*(2*a)) + d (2*(2*(2*a))) := by
    let u := fun i : ℕ => nu S ((i:G)*a)
    have h : Profile u := sample rough S dense small a ha
    have h' : Profile (fun i => u (2*i)) := by
      have eq : (fun i => u (2*i)) = (fun i : ℕ => nu S ((i:G)*(2*a))) := by
        funext i
        unfold u
        rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:G),mul_assoc]
      rw [eq]
      exact sample rough S dense small _ (dn _ ha)
    have a2 := dn _ ha
    have a4 := dn _ a2
    have a8 := dn _ a4
    have t := clips u h h'
    have e1 : c (u 1) = d a := by simp [u,d]
    have e2 : c (u 2) = d (2*a) := by simp [u,d]
    have e4 : c (u 4) = d (2*(2*a)) := by
      simp only [u,d,Nat.cast_ofNat,show (4:G)*a = 2*(2*a) by ring]
    have e8 : c (u 8) = d (2*(2*(2*a))) := by
      simp only [u,d,Nat.cast_ofNat,show (8:G)*a = 2*(2*(2*a)) by ring]
    rw [e1,e2,e4,e8] at t
    exact t (one a ha) (one _ a2) (one _ a4) (one _ a8) (two a ha) (two _ a2) (two _ a4)
  unfold J
  split
  · subst j
    exact pair weak d sym s cost _ (by norm_num [s]) (fun a ha => (both a ha).1) r nz uniq
  split
  · subst j
    exact triple weak d sym s cost _ (by norm_num [s]) (fun a ha => (both a ha).2) r nz uniq
  exact Joint177.paid weak d s cost j r nz uniq

theorem half (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (j : ℕ) (r : ℕ → G) (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k)
    (v : G) (inv : 2*v=1) :
    J j ≤ ∑ i ∈ range j, (c (nu S (r i))+c (nu S (v*r i))) := by
  have mul (x : G) : 2*(v*x)=x := by rw [← mul_assoc,inv,one_mul]
  have hn (i : ℕ) (hi : i ∈ range j) : v*r i ≠ 0 := by
    intro e
    exact nz i hi (by rw [← mul (r i),e,mul_zero])
  have hu (i : ℕ) (hi : i ∈ range j) (k : ℕ) (hk : k ∈ range j)
      (eq : v*r i = v*r k ∨ v*r i = -(v*r k)) : i = k := by
    apply uniq i hi k hk
    rcases eq with e|e
    · exact Or.inl (by rw [← mul (r i),e,mul])
    · exact Or.inr (by rw [← mul (r i),e,mul_neg,mul])
  refine (joint rough S dense small j (fun i => v*r i) hn hu).trans_eq ?_
  exact sum_congr rfl fun i _ => by rw [mul,add_comm]

#print axioms joint
#print axioms half
end
end Queens.Chain178
