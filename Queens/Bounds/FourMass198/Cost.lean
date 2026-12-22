import Queens.Bounds.Score198.Core

namespace Queens.FourMass198
open Finset Score198

def collisions : List ℕ → ℕ
 | [] => 0
 | a::l => l.count a + collisions l

def slots (a b c d : ℕ) :=
  [a,b,c,d,a+b,b-a,a+c,c-a,a+d,d-a,b+c,c-b,b+d,d-b,c+d,d-c]

/-- The sum of squared residuals changes at exactly one index per insertion. -/
theorem residual (f : ℕ → ℝ) (A : Finset ℕ) (l : List ℕ) (mem : ∀ i ∈ l, i ∈ A) :
    ∑ i ∈ A, ((l.count i : ℝ) - 3*f i)^2 =
      9 * (∑ i ∈ A, (f i)^2) - 6 * (l.map f).sum + l.length + 2*(collisions l : ℝ) := by
  induction l with
  | nil =>
    simp only [List.count_nil,Nat.cast_zero,List.map_nil,List.sum_nil,List.length_nil,
      collisions,mul_zero,add_zero,sub_zero,zero_sub,neg_sq,mul_pow,mul_sum]
    norm_num
  | cons a l ih =>
    have ha := mem a (by simp)
    have hi := ih (fun i h => mem i (by simp [h]))
    have inc (i : ℕ) :
        (((a::l).count i : ℝ) - 3*f i)^2 =
        ((l.count i : ℝ) - 3*f i)^2 +
        (if a = i then 2*(l.count a : ℝ) + 1 - 6*f a else 0) := by
      by_cases h : a = i
      · subst i
        simp
        ring
      · simp [h]
    simp_rw [inc]
    rw [sum_add_distrib,hi,sum_ite_eq_of_mem A a (fun _ => 2*(l.count a : ℝ) + 1 - 6*f a) ha]
    simp only [List.map_cons,List.sum_cons,List.length_cons,collisions,Nat.cast_add,Nat.cast_one]
    ring

theorem cost {N : ℕ} {f : ℕ → ℝ} (p : Profile N f) (a b c d : ℕ)
    (ha : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d) (hd : 4*d < N)
    (high : 3422/1000 ≤ f a + f b + f c + f d) : 11 ≤ collisions (slots a b c d) := by
  let L := slots a b c d
  have small : ∀ i ∈ L.toFinset, 0 < i ∧ 2*i < N := by
    intro i hi
    simp only [L,slots,List.mem_toFinset,List.mem_cons,List.not_mem_nil,or_false] at hi
    omega
  have strip (x y : ℕ) (xy : x < y) : 2*(f x + f y) - 2 ≤ f (x+y) + f (y-x) := by
    rw [← show gap x y = y-x by unfold gap; omega]
    exact p.strip x y
  have score : 11954/1000 ≤ (L.map f).sum := by
    simp only [L,slots,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil]
    linarith only [high,strip a b ab,strip a c (by omega),strip a d (by omega),
      strip b c bc,strip b d (by omega),strip c d cd]
  have h := residual f L.toFinset L (by simp)
  have z : 0 ≤ ∑ i ∈ L.toFinset, ((L.count i : ℝ) - 3*f i)^2 :=
    sum_nonneg fun _ _ => sq_nonneg _
  rw [h,show L.length = 16 by rfl] at z
  by_contra! H
  have few : (collisions L : ℝ) ≤ 10 := by
    exact_mod_cast (show collisions L ≤ 10 by unfold L; omega)
  norm_num only [Nat.cast_ofNat] at z
  linarith only [few,z,p.mass _ small,score]

#print axioms residual
#print axioms cost
end Queens.FourMass198
