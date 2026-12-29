import Queens.Bounds.Path180.Four
import Queens.Bounds.Chain178.Final
import Queens.Bounds.Gram181.Raw

namespace Queens.Gram181
open Finset Mask173 Orbit171
open Tight177 (s)
open Chain178 (c splitCut)
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Under the stated modulus and density bounds, for a nonzero starting frequency
one can price distinct exponents from 0 through 9 by rank, including nonconsecutive
pairs. -/
private theorem orbitCost (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N) (a : G) (ha : a ≠ 0)
    (j : ℕ) (k : ℕ → ℕ) (bound : ∀ i ∈ range j, k i < 10)
    (inj : ∀ i ∈ range j, ∀ t ∈ range j, k i = k t → i=t) :
    s j ≤ ∑ i ∈ range j, c (nu S (2^(k i)*a)) := by
  have weak : 1000 < N.minFac := by omega
  apply Tight177.cost rough S dense small j (fun i => 2^(k i)*a)
  · intro i _ e
    exact ha (((Arc175.unit weak).pow (k i)).mul_right_inj.mp (by rw [e,mul_zero]))
  · intro i hi t ht eq
    have h : Signed (2^(k i)*a) (2^(k t)*a) := eq
    rcases lt_trichotomy (k i) (k t) with l|e|l
    · exact (separate weak ha l (bound t ht) h.symm).elim
    · exact inj i hi t ht e
    · exact (separate weak ha l (bound i hi) h).elim

/-- A block of consecutive exponents, possibly skipping the clipped vertex. -/
private def Prices (u : ℕ → ℝ) : Prop :=
  ∀ j b t : ℕ, b+j ≤ 9 →
    s j ≤ ∑ i ∈ range j, c (u (2^(if b+i < t then b+i else b+i+1)))

private theorem skip (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N) (a : G) (ha : a ≠ 0) :
    Prices (fun i => nu S ((i : G)*a)) := by
  intro j b t h
  let k := fun i : ℕ => if b+i < t then b+i else b+i+1
  have f := orbitCost rough S dense small a ha j k
    (by intro i hi; have := mem_range.mp hi; unfold k; split <;> omega)
    (by
      intro i hi r hr eq
      unfold k at eq
      split at eq <;> split at eq <;> omega)
  simpa only [Nat.cast_pow,Nat.cast_ofNat,k] using f

private theorem two (u : ℕ → ℝ) (h : Profile u) (price : Prices u) :
    3916/10000 ≤ c (u 1)+2*c (u 2)+c (u 4) := by
  have b := price 1 1 9 (by decide)
  have ab := price 2 0 9 (by decide)
  have ac := price 2 0 1 (by decide)
  have bc := price 2 1 9 (by decide)
  norm_num [s,sum_range_succ] at b ab ac bc
  rcases splitCut (u 2) with y|y
  · linarith only [y,ac]
  rcases splitCut (u 1) with x|x
  · linarith only [x,b,bc]
  rcases splitCut (u 4) with z|z
  · linarith only [z,b,ab]
  linarith only [x,y,z,raw121 u h]

private theorem three (u : ℕ → ℝ) (h : Profile u) (shift : Profile (fun i => u (2*i)))
    (price : Prices u) :
    7833/10000 ≤ c (u 1)+2*c (u 2)+2*c (u 4)+c (u 8) := by
  have b := price 1 1 9 (by decide)
  have d := price 1 2 9 (by decide)
  have bd := price 2 1 9 (by decide)
  have ade := price 3 0 1 (by decide)
  have abe := price 3 0 2 (by decide)
  norm_num [s,sum_range_succ] at b d bd ade abe
  rcases splitCut (u 2) with y|y
  · linarith only [y,ade,d]
  rcases splitCut (u 4) with z|z
  · linarith only [z,abe,b]
  have suffixBound := raw221 _ shift
  norm_num at suffixBound
  rcases splitCut (u 1) with x|x <;> rcases splitCut (u 8) with w|w
  · linarith only [x,w,bd]
  · linarith only [x,y,z,w,suffixBound]
  · linarith only [x,y,z,w,raw122 u h]
  · linarith only [x,y,z,w,raw1221 u h]

private theorem four (u : ℕ → ℝ) (h : Profile u) (shift : Profile (fun i => u (2*i)))
    (price : Prices u) :
    12539/10000 ≤ c (u 1)+2*c (u 2)+2*c (u 4)+2*c (u 8)+c (u 16) := by
  have de := price 2 1 1 (by decide)
  have be := price 2 1 2 (by decide)
  have bd := price 2 1 3 (by decide)
  have adef := price 4 0 1 (by decide)
  have abef := price 4 0 2 (by decide)
  have abdf := price 4 0 3 (by decide)
  norm_num [s,sum_range_succ] at de be bd adef abef abdf
  rcases splitCut (u 2) with y|y
  · linarith only [y,adef,de]
  rcases splitCut (u 4) with z|z
  · linarith only [z,abef,be]
  rcases splitCut (u 8) with w|w
  · linarith only [w,abdf,bd]
  have suffixBound := raw2221 _ shift
  have middle := raw111 _ shift
  norm_num at suffixBound middle
  rcases splitCut (u 1) with x|x <;> rcases splitCut (u 16) with v|v
  · linarith only [x,y,z,w,v,middle]
  · linarith only [x,y,z,w,v,suffixBound]
  · linarith only [x,y,z,w,v,raw1222 u h]
  · linarith only [x,y,z,w,v,raw12221 u h]

def J (j : ℕ) : ℝ :=
  if j = 2 then 3916/10000 else if j = 3 then 7833/10000 else
  if j = 4 then 12539/10000 else Chain178.J j

theorem joint (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (j : ℕ) (r : ℕ → G) (nz : ∀ i ∈ range j, r i ≠ 0)
    (uniq : ∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) :
    J j ≤ ∑ i ∈ range j, (c (nu S (r i))+c (nu S (2*r i))) := by
  have weak : 1000 < N.minFac := by omega
  let d := fun a => c (nu S a)
  have sym (a : G) : d (-a) = d a := by simp only [d,nu,Mask173.reflect,Complex.norm_conj]
  have cost := Tight177.cost rough S dense small
  have all (a : G) (ha : a ≠ 0) :
      3916/10000 ≤ d a + 2*d (2*a) + d (2*(2*a)) ∧
      7833/10000 ≤ d a + 2*d (2*a) + 2*d (2*(2*a)) + d (2*(2*(2*a))) ∧
      12539/10000 ≤ d a + 2*d (2*a) + 2*d (2*(2*a)) + 2*d (2*(2*(2*a))) +
        d (2*(2*(2*(2*a)))) := by
    let u := fun i : ℕ => nu S ((i:G)*a)
    have h : Profile u := sample rough S dense small a ha
    have price : Prices u := skip rough S dense small a ha
    have shift : Profile (fun i => u (2*i)) := by
      have eq : (fun i => u (2*i)) = (fun i : ℕ => nu S ((i:G)*(2*a))) := by
        funext i
        unfold u
        rw [Nat.cast_mul,Nat.cast_ofNat,mul_comm (2:G),mul_assoc]
      rw [eq]
      have nz2 : 2*a ≠ 0 := fun e => ha ((Arc175.unit weak).mul_right_inj.mp (by rw [e,mul_zero]))
      exact sample rough S dense small _ nz2
    have e1 : c (u 1) = d a := by simp [u,d]
    have e2 : c (u 2) = d (2*a) := by simp [u,d]
    have e4 : c (u 4) = d (2*(2*a)) := by
      simp only [u,d,Nat.cast_ofNat,show (4:G)*a = 2*(2*a) by ring]
    have e8 : c (u 8) = d (2*(2*(2*a))) := by
      simp only [u,d,Nat.cast_ofNat,show (8:G)*a = 2*(2*(2*a)) by ring]
    have e16 : c (u 16) = d (2*(2*(2*(2*a)))) := by
      simp only [u,d,Nat.cast_ofNat,show (16:G)*a = 2*(2*(2*(2*a))) by ring]
    rw [← e1,← e2,← e4,← e8,← e16]
    exact ⟨two u h price,three u h shift price,four u h shift price⟩
  unfold J
  split
  · subst j
    exact Chain178.pair weak d sym s cost _ (by norm_num [s]) (fun a ha => (all a ha).1) r nz uniq
  split
  · subst j
    exact Chain178.triple weak d sym s cost _ (by norm_num [s]) (fun a ha => (all a ha).2.1) r nz uniq
  split
  · subst j
    exact Path180.four weak d sym s cost _ (by norm_num [s]) (fun a ha => (all a ha).2.2) r nz uniq
  exact Chain178.joint rough S dense small j r nz uniq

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
end Queens.Gram181
