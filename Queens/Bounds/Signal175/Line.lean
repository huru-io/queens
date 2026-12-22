import Queens.Bounds.Signal175.Actual
import Queens.Bounds.Signal175.Price

open Queens.Connect174 (value even ordered)
namespace Queens.Signal175
open Finset Mask173 Fourier171.Fifth
noncomputable section
variable {N m : ℕ} [NeZero N]
local notation "G" => ZMod N

structure FirstFour (ν : ℕ → ℝ) : Prop where
  one : Fourier171.Fifth.mask ν 1 ≤ 384826689/200000000
  two : Fourier171.Fifth.mask ν 2 ≤ 72630013/20000000
  three : Fourier171.Fifth.mask ν 3 ≤ 502327993/100000000
  four : Fourier171.Fifth.mask ν 4 ≤ 614228793/100000000

theorem line (rough : 1000 < N.minFac) (S : Finset G) (dense : 1111*N ≤ 10000*#S)
    (f : G → ℝ) (zero : ∀ i ∈ S, f i = 0)
    (l : ℕ → G) (P : Pairs l m)
    (sorted : ∀ i j, i ≤ j → j < m → value f (l j) ≤ value f (l i))
    (pre : FirstFour (fun i => nu S (l i)))
    (d : G → ℝ) (sym : ∀ a, d (-a) = d a)
    (pay : ∀ j ≤ m, ∑ i ∈ range j, loss i ≤ ∑ i ∈ range j, d (l i)) :
    beta * ((N:ℝ) * ∑ j, (f j)^2) ≤
      ∑ a ∈ univ.erase (0:G), (d a * (value f a)^2 +
        weight * (value f a-value f (2*a))^2) := by
  have unit : IsUnit (2:G) := by
    simpa using Orbit171.small_unit rough (d:=2) (by decide) (by decide)
  have hs : 0 < #S := by have := NeZero.pos N; omega
  obtain ⟨hm,p,_,onto,doubling,cuts⟩ :=
    Orbit171.enumeration (m:=m) rough l P.nz P.complete P.unique
  obtain ⟨mass,can,norm⟩ := Mask173.ranked unit l P S hs dense f zero
  let x := fun i => if i < m then value f (l i) else 0
  have xp (i) : 0 ≤ x i := by unfold x; split; exact norm_nonneg _; exact le_rfl
  have xa : Antitone x := by
    intro i j ij
    by_cases e : j < m
    · simp only [x,ite_eq_left e,ite_eq_left (lt_of_le_of_lt ij e)]
      exact sorted _ _ ij e
    · exact (show x j = 0 from ite_eq_right e).trans_le (xp i)
  have caps : Caps (fun i => nu S (l i)) m :=
    ⟨pre.one,pre.two,pre.three,pre.four,mass⟩
  have xi (i) (hi : i ∈ range m) : x i = value f (l i) := ite_eq_left (mem_range.mp hi)
  have xc : |‖coeff f 0‖| ≤ 2 * ∑ i ∈ range m, nu S (l i) * x i := by
    rw [abs_of_nonneg (norm_nonneg _)]
    refine can.trans_eq ?_
    congr 1
    exact sum_congr rfl (fun i hi => by rw [xi i hi]; rfl)
  have t := Fourier171.Fifth.ranked hm _ x (fun i => d (l i)) p xa xp cuts pay caps _ xc
  have mx : ∑ i ∈ range m, (x i)^2 = ∑ i ∈ range m, ‖coeff f (l i)‖^2 :=
    sum_congr rfl (fun i hi => by rw [xi i hi]; rfl)
  rw [mx,norm] at t
  refine t.trans_eq ?_
  have ev (a : G) : d (-a)*(value f (-a))^2 + weight*(value f (-a)-value f (2*(-a)))^2 =
      d a*(value f a)^2 + weight*(value f a-value f (2*a))^2 := by
    rw [mul_neg,even,even,sym]
  rw [pairSum unit l P _ ev, mul_sum _ _ weight,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro i hi
  have hp : p i ∈ range m := by rw [← onto]; exact mem_image_of_mem p hi
  rw [xi i hi,xi _ hp]
  rcases doubling i hi with e|e
  · rw [e]
  · rw [e,even]

#print axioms line

/-- No ranking or permutation is assumed. It remains to supply the four
mask caps and the even losses with their cumulative payments. -/
theorem endpoint (rough : 1000 < N.minFac) (S : Finset G) (dense : 1111*N ≤ 10000*#S)
    (f : G → ℝ) (zero : ∀ i ∈ S, f i = 0)
    (d : G → ℝ) (sym : ∀ a, d (-a) = d a)
    (data : ∀ (t : ℕ) (r : ℕ → G), Pairs r t →
      (∀ i j, i ≤ j → j < t → value f (r j) ≤ value f (r i)) →
      FirstFour (fun i => nu S (r i)) ∧
      (∀ j ≤ t, ∑ i ∈ range j, loss i ≤ ∑ i ∈ range j, d (r i))) :
    beta * ((N:ℝ) * ∑ j, (f j)^2) ≤
      ∑ a ∈ univ.erase (0:G), (d a * (value f a)^2 +
        weight * (value f a-value f (2*a))^2) := by
  obtain ⟨t,r,P,sorted⟩ := ordered f
  obtain ⟨pre,pay⟩ := data t r P sorted
  exact line rough S dense f zero r P sorted pre d sym pay

#print axioms endpoint

end
end Queens.Signal175
