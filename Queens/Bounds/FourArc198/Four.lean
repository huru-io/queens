import Queens.Bounds.Grid198.Arc
import Queens.Bounds.Cos198.Taylor

namespace Queens.FourArc198
open Finset Mask173 Prefix183 ZMod
open Layer186 (phase value energy twice character)
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def level (z : ℝ) := 39*z-114*z^2+134*z^3
def H (z : ℝ) := 39*z-114*z^2+144*z^3-80*z^4+16*z^5
def radius (i : ℕ) : ℝ := (i:ℝ)*74/24000
def cutoff (i : ℕ) : ℝ := (6.28 * radius i)^2/2 - (6.28 * radius i)^4/24

theorem far (z : ℝ) (hz : 1/8 ≤ z) : 305/100 ≤ H z := by
  let t := z - 1/8
  have ht : 0 ≤ t := sub_nonneg.mpr hz
  rw [show z = t + 1/8 from by unfold t;ring]
  have h : H (t + 1/8) - 305/100 =
    t*((399987*t^2-889910*t+385442)/100000)^2 +
    ((-109069*t^2+161798*t+55223)/100000)^2 +
    10399831*t^5/10000000000 + 8815579*t^4/10000000000 + 2726379*t^3/2500000000 +
    1002241*t^2/1000000000 + 2458807*t/2500000000 + 19981167/20000000000 := by unfold H;ring
  rw [← sub_nonneg,h]
  positivity

theorem rising : Monotone level := by
  intro x y h
  have h' : 0 ≤ 39-114*(x+y)+134*(x^2+x*y+y^2) := by
    nlinarith only [sq_nonneg (x+y-38/67),sq_nonneg (x-y)]
  unfold level
  linarith only [mul_nonneg (sub_nonneg.mpr h) h']

theorem minor (x z : ℝ) (hx : 0 ≤ x) (hz : z ≤ 1065/10000) (h : z ≤ x) :
    level z ≤ H x := by
  rcases le_total (1/8:ℝ) x with high | low
  · exact (rising hz).trans ((show level (1065/10000) ≤ 305/100 by norm_num [level]).trans (far x high))
  refine (rising h).trans ?_
  have h' : 0 ≤ 10-80*x+16*x^2 := by nlinarith
  have h'' := mul_nonneg (pow_nonneg hx 3) h'
  unfold level H
  linarith only [h'']

theorem rad_bound (i : ℕ) (h : i ≤ 24) : 0 ≤ radius i ∧ radius i ≤ 74/1000 := by
  have hi : (i:ℝ) ≤ 24 := by exact_mod_cast h
  unfold radius
  constructor
  · positivity
  · linarith

theorem cut_mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ 24) : cutoff i ≤ cutoff j := by
  have le : radius i ≤ radius j := by
    unfold radius
    gcongr
  have hi := rad_bound i (h.trans hj)
  have hh := rad_bound j hj
  have hs : (6.28*radius i)^2 ≤ (6.28*radius j)^2 := by gcongr; exact mul_nonneg (by norm_num) hi.1
  have h1 : (6.28*radius i)^2 ≤ 1 := by nlinarith [hi.1,hi.2]
  have h2 : (6.28*radius j)^2 ≤ 1 := by nlinarith [hh.1,hh.2]
  have hz : 0 ≤ 12-((6.28*radius i)^2+(6.28*radius j)^2) := by linarith
  unfold cutoff
  linarith only [mul_nonneg (sub_nonneg.mpr hs) hz]

theorem cut_max (i : ℕ) (h : i ≤ 24) : cutoff i ≤ 1065/10000 :=
  (cut_mono i 24 h le_rfl).trans (by norm_num [cutoff,radius])

set_option maxHeartbeats 16000000 in
set_option maxRecDepth 16384 in
theorem numerical : 1082/1000 ≤ ∑ i ∈ Finset.range 24,
    (level (cutoff (i+1))-level (cutoff i))*((1-(radius (i+1)+1/20000)/(112/1000))^2 -1/1000000) := by
  norm_num [sum_range_succ,level,cutoff,radius]

def window (a : G) (i : ℕ) : Finset G :=
  univ.filter (fun x => 1-Real.cos (phase a x) < 1-Real.cos (2*Real.pi*radius (i+1)))

def delta (i : ℕ) := level (cutoff (i+1)) - level (cutoff i)
theorem delta_pos (i : ℕ) (hi : i ∈ range 24) : 0 ≤ delta i :=
  sub_nonneg.mpr (rising (cut_mono i (i+1) (by omega) (mem_range.mp hi)))

theorem pointwise (a x : G) (n : ℕ) (hn : n ≤ 24) :
    ∑ i ∈ range n, (if x ∈ window a i then 0 else delta i) ≤ H (1-Real.cos (phase a x)) := by
  have hx : 0 ≤ 1-Real.cos (phase a x) := sub_nonneg.mpr (Real.cos_le_one _)
  have zero : cutoff 0 = 0 := by norm_num [cutoff,radius]
  have base : level (cutoff 0) = 0 := by norm_num [zero,level]
  induction n with
  | zero =>
      rw [sum_range_zero,← base]
      exact minor _ _ hx (cut_max 0 (by decide)) (by rw [zero];exact hx)
  | succ n ih =>
      have small : n < 24 := hn
      rw [sum_range_succ]
      split
      · rw [add_zero]; exact ih (by omega)
      · rename_i outside
        have rad := rad_bound (n+1) hn
        have t := Cos198.taylor (radius (n+1)) rad.1 rad.2
        have h : cutoff (n+1) ≤ 1-Real.cos (phase a x) := by
          rw [cutoff,show (6.28:ℝ) = 628/100 by norm_num]
          apply t.trans
          simp only [window,mem_filter,mem_univ,true_and,not_lt] at outside
          exact outside
        have p : ∑ i ∈ range n, (if x ∈ window a i then 0 else delta i) ≤
            ∑ i ∈ range n, delta i := by
          apply sum_le_sum
          intro i hi
          split
          · exact delta_pos i (mem_range.mpr ((mem_range.mp hi).trans small))
          · exact le_rfl
        unfold delta at p
        rw [sum_range_sub (fun i => level (cutoff i)),base,sub_zero] at p
        unfold delta
        linarith only [p,minor _ _ hx (cut_max (n+1) hn) h]

theorem enough (rough : 10000 < N.minFac) (a : G) (ha : a ≠ 0) :
    1082/1000 ≤ value (range 24) (window a) delta := by
  apply numerical.trans
  refine sum_le_sum fun i hi => ?_
  have hr := rad_bound (i+1) (mem_range.mp hi)
  have arc : ((window a i).card:ℝ)/N ≤ 2*radius (i+1)+1/10000 :=
    Grid198.arc rough a ha _ hr.1 (by linarith only [hr.2])
  change delta i * _ ≤ delta i * _
  apply mul_le_mul_of_nonneg_left _ (delta_pos i hi)
  apply sub_le_sub
  · apply pow_le_pow_left₀
    · linarith only [hr.2]
    · apply le_max_of_le_right
      apply sub_le_sub_left
      apply (div_le_div_iff₀ (by norm_num) (by norm_num)).mpr
      exact (mul_le_mul_of_nonneg_right arc (by norm_num : (0:ℝ) ≤ 112/1000)).trans (by linarith only [hr.1])
  · norm_num

theorem step (a b x : G) :
    Real.cos (phase (b+a) x) + Real.cos (phase (b-a) x) =
      2* Real.cos (phase a x)* Real.cos (phase b x) := by
  simp only [← character]
  rw [show -(x*(b+a)) = -(x*b) + -(x*a) by ring,
    show -(x*(b-a)) = -(x*b) + -(-(x*a)) by ring,
    AddChar.map_add_eq_mul,AddChar.map_add_eq_mul,AddChar.map_neg_eq_conj _ (-(x*a))]
  simp only [Complex.mul_re,Complex.conj_re,Complex.conj_im]
  ring

theorem expansion (a x : G) :
    H (1-Real.cos (phase a x)) =
      (1-Real.cos (phase a x)) + (1-Real.cos (phase (2*a) x)) +
      (1-Real.cos (phase (3*a) x)) + (1-Real.cos (phase (5*a) x)) := by
  have h3 := step a (2*a) x
  have h4 := step a (3*a) x
  have h5 := step a (4*a) x
  rw [show 2*a+a=3*a by ring,show 2*a-a=a by ring] at h3
  rw [show 3*a+a=4*a by ring,show 3*a-a=2*a by ring] at h4
  rw [show 4*a+a=5*a by ring,show 4*a-a=3*a by ring] at h5
  rw [H,eq_sub_of_add_eq h5,eq_sub_of_add_eq h4,eq_sub_of_add_eq h3,twice,Real.cos_two_mul]
  ring

theorem energy4 (S : Finset G) (pos : 0 < S.card) (a : G) :
    (∑ x, (differences S x : ℝ) * H (1-Real.cos (phase a x))) / (S.card:ℝ)^2 =
      (1-nu S a^2) + (1-nu S (2*a)^2) + (1-nu S (3*a)^2) + (1-nu S (5*a)^2) := by
  simp only [← energy S pos,← add_div,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [expansion]
  ring

theorem heavy (u v w y : ℝ)
    (h : 1082/1000 ≤ (1-u^2)+(1-v^2)+(1-w^2)+(1-y^2)) :
    u+v+w+y < 3422/1000 := by
  nlinarith only [h,sq_nonneg (u-855/1000),sq_nonneg (v-855/1000),
    sq_nonneg (w-855/1000),sq_nonneg (y-855/1000)]

theorem four (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N)
    (a : G) (ha : a ≠ 0) :
    nu S a + nu S (2*a) + nu S (3*a) + nu S (5*a) < 3422/1000 := by
  have pos : 0 < S.card := by have := NeZero.pos N; omega
  apply heavy
  rw [← energy4 S pos a]
  have den : (560684:ℝ)*N ≤ 5000001*S.card := by exact_mod_cast dense
  have h := layers S 10000 (560684/5000001) (by decide) rough.le (by norm_num)
    (by linarith only [den]) small (range 24) (window a) delta
    (fun x => H (1 - Real.cos (Layer186.phase a x))) delta_pos
    (fun x => pointwise a x 24 le_rfl)
  exact (enough rough a ha).trans (by simpa only [Layer186.value,Nat.cast_ofNat] using h)

#print axioms far
#print axioms minor
#print axioms numerical
#print axioms pointwise
#print axioms enough
#print axioms energy4
#print axioms four
end
end Queens.FourArc198
