import Queens.Bounds.Fifth198.Level
namespace Queens.Fifth198
open Finset
noncomputable section

def H (z : ℝ) := 354*z - 1024*z^2 + 1196*z^3 - 608*z^4 + 112*z^5

theorem far (z : ℝ) (hz : 1/8 ≤ z) : 55/2 ≤ H z := by
  let t := z - 1/8
  have ht : 0 ≤ t := sub_nonneg.mpr hz
  rw [show z = t + 1/8 from by unfold t;ring]
  have h : H (t + 1/8) - 55/2 =
    t*((105825*t^2-257002*t+128927)/10000)^2 +
    ((-24363*t^2+49015*t-17120)/10000)^2 +
    1711*t^5/160000 + 917531*t^4/100000000 + 109667*t^3/12500000 +
    1084363*t^2/100000000 + 512073*t/50000000 + 319167/32000000 := by unfold H;ring
  rw [← sub_nonneg,h]
  positivity

theorem rising : Monotone level := by
  intro x y h
  have h' : 0 ≤ 354-1024*(x+y)+1120*(x^2+x*y+y^2) := by
    nlinarith only [sq_nonneg (x+y-64/105),sq_nonneg (x-y)]
  unfold level
  linarith only [mul_nonneg (sub_nonneg.mpr h) h']

theorem minor (x z : ℝ) (hx : 0 ≤ x) (hz : z ≤ 1065/10000) (h : z ≤ x) :
    level z ≤ H x := by
  rcases le_total (1/8:ℝ) x with high | low
  · exact (rising hz).trans ((show level (1065/10000) ≤ 55/2 by norm_num [level]).trans (far x high))
  refine (rising h).trans ?_
  have h' : 0 ≤ 76-608*x+112*x^2 := by nlinarith
  have h'' := mul_nonneg (pow_nonneg hx 3) h'
  unfold level H
  linarith only [h'']

theorem rad_bound (i : ℕ) (h : i ≤ 64) : 0 ≤ radius i ∧ radius i ≤ 74/1000 := by
  have hi : (i:ℝ) ≤ 64 := by exact_mod_cast h
  unfold radius
  constructor
  · positivity
  · linarith

theorem cut_mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ 64) : cutoff i ≤ cutoff j := by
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

theorem cut_max (i : ℕ) (h : i ≤ 64) : cutoff i ≤ 1065/10000 :=
  (cut_mono i 64 h le_rfl).trans (by norm_num [cutoff,radius])

#print axioms far
#print axioms rising
#print axioms minor
#print axioms cut_mono
#print axioms cut_max
end
end Queens.Fifth198
