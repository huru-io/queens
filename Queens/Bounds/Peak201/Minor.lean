import Queens.Bounds.Peak201.Level

namespace Queens.Peak201
noncomputable section
theorem far (z : ℝ) (hz : 1/6 ≤ z) (hu : z ≤ 2) : 26013/100 ≤ H z := by
  rw [← sub_nonneg]
  rcases le_total z (5699/5000:ℝ) with left|right
  · let u := 5699/5000-z
    let v := z-1/6
    have ha : 0 ≤ u := sub_nonneg.mpr left
    have hb : 0 ≤ v := sub_nonneg.mpr hz
    have h : H z - 26013/100 =
      (13283/900*u^4+50549357/45000*u^3*v+29675322407/56250000*u^2*v^2+
      1138693647/7812500000*u*v^3+2072046906719/78125000000000*v^4)/(5699/5000-1/6)^4 := by
      unfold H u v
      ring
    rw [h]
    positivity
  · let u := 2-z
    let v := z-5699/5000
    have ha : 0 ≤ u := sub_nonneg.mpr hu
    have hb : 0 ≤ v := sub_nonneg.mpr right
    have h : H z - 26013/100 =
      (2072046906719/78125000000000*u^4+138726311/1953125000*u^3*v+
      1287671161/3125000*u^2*v^2+3883357/5000*u*v^3+987/100*v^4)/(2-5699/5000)^4 := by
      unfold H u v
      ring
    rw [h]
    positivity

theorem rising (x y : ℝ) (lo : 0 ≤ x) (le : x ≤ y) (hi : y ≤ 1/6) : H x ≤ H y := by
  have yy := lo.trans le
  have s : 0 ≤ 2279-4240*(x+y) := by linarith
  have t : 0 ≤ 2880-648*(x+y) := by linarith
  have v : 0 ≤ (2880-648*(x+y))*(x^2+y^2) + 2880*x*y :=
    add_nonneg (mul_nonneg t (by positivity)) (by positivity)
  unfold H
  linarith only [mul_nonneg (sub_nonneg.mpr le) (add_nonneg s v)]

theorem minor (x z : ℝ) (hu : x ≤ 2) (hz : z ≤ 15362/100000) (lo : 0 ≤ z) (h : z ≤ x) :
    H z ≤ H x := by
  rcases le_total (1/6:ℝ) x with high|low
  · exact (rising _ _ lo hz (by norm_num)).trans
      ((show H (15362/100000) ≤ 26013/100 by norm_num [H]).trans (far x high hu))
  exact rising _ _ lo h low

theorem rad_bound (i : ℕ) (h : i ≤ 200000) : 0 ≤ radius i ∧ radius i ≤ 894/10000 := by
  have hi : (i:ℝ) ≤ 200000 := by exact_mod_cast h
  unfold radius
  constructor
  · positivity
  · linarith

theorem cut_mono (i j : ℕ) (h : i ≤ j) (hj : j ≤ 200000) : cutoff i ≤ cutoff j := by
  have le : radius i ≤ radius j := by
    unfold radius
    gcongr
  have hi := rad_bound i (h.trans hj)
  have hh := rad_bound j hj
  have hs : (6.28318*radius i)^2 ≤ (6.28318*radius j)^2 := by gcongr; exact mul_nonneg (by norm_num) hi.1
  have h1 : (6.28318*radius i)^2 ≤ 1 := by nlinarith [hi.1,hi.2]
  have h2 : (6.28318*radius j)^2 ≤ 1 := by nlinarith [hh.1,hh.2]
  have hz : 0 ≤ 12-((6.28318*radius i)^2+(6.28318*radius j)^2) := by linarith
  unfold cutoff
  linarith only [mul_nonneg (sub_nonneg.mpr hs) hz]

theorem cut_max (i : ℕ) (h : i ≤ 200000) : cutoff i ≤ 15362/100000 :=
  (cut_mono i 200000 h le_rfl).trans (by norm_num [cutoff,radius])

theorem cut_nonneg (i : ℕ) (h : i ≤ 200000) : 0 ≤ cutoff i := by
  have u := cut_mono 0 i (Nat.zero_le i) h
  simpa [cutoff,radius] using u

theorem taylor (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 894/10000) :
    ((628318/100000)*r)^2/2 - ((628318/100000)*r)^4/24 ≤ 1 - Real.cos (2*Real.pi*r) := by
  let x := 314159/100000 * r
  have xp : 0 ≤ x := by unfold x; positivity
  have xl : x ≤ 1 := by unfold x; linarith only [hi]
  have arg : 2*x ≤ 2*Real.pi*r := by
    rw [mul_assoc]
    apply mul_le_mul_of_nonneg_left _ (by norm_num)
    exact mul_le_mul_of_nonneg_right (by linarith only [Real.pi_gt_d6]) lo
  have endp : 2*Real.pi*r ≤ Real.pi := by
    linarith only [mul_le_mul_of_nonneg_left hi Real.pi_pos.le,Real.pi_pos]
  have cmp := Real.cos_le_cos_of_nonneg_of_le_pi (show 0 ≤ 2*x by positivity) endp arg
  rw [Real.cos_two_mul_eq_one_sub] at cmp
  have xp3 : 0 ≤ x - x^3/6 := by
    have p := pow_le_pow_left₀ xp xl 2
    nlinarith only [mul_le_mul_of_nonneg_left p xp,xp]
  have s := pow_le_pow_left₀ xp3 (Real.sin_ge_sub_cube xp) 2
  rw [show 628318/100000*r = 2*x by unfold x;ring]
  linarith only [cmp,s,sq_nonneg (x^3)]

#print axioms far
#print axioms minor
#print axioms cut_max
#print axioms taylor
end
end Queens.Peak201
