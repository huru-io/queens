import Queens.Bounds.Ninth204.Numerical
import Mathlib.Analysis.Calculus.Deriv.MeanValue

set_option maxHeartbeats 5000000
set_option maxRecDepth 16384

namespace Queens.Ninth204
open Finset Mask173 Layer186 Prefix183 ZMod
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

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
      102*(1-Real.cos (phase a x)) + 110*(1-Real.cos (phase (2*a) x)) +
      120*(1-Real.cos (phase (3*a) x)) + 135*(1-Real.cos (phase (4*a) x)) +
      72*(1-Real.cos (phase (9*a) x)) := by
  have h3 := step a (2*a) x
  rw [show 2*a+a=3*a by ring,show 2*a-a=a by ring] at h3
  have h4 := step a (3*a) x
  rw [show 3*a+a=4*a by ring,show 3*a-a=2*a by ring] at h4
  have h5 := step a (4*a) x
  rw [show 4*a+a=5*a by ring,show 4*a-a=3*a by ring] at h5
  have h6 := step a (5*a) x
  rw [show 5*a+a=6*a by ring,show 5*a-a=4*a by ring] at h6
  have h7 := step a (6*a) x
  rw [show 6*a+a=7*a by ring,show 6*a-a=5*a by ring] at h7
  have h8 := step a (7*a) x
  rw [show 7*a+a=8*a by ring,show 7*a-a=6*a by ring] at h8
  have h9 := step a (8*a) x
  rw [show 8*a+a=9*a by ring,show 8*a-a=7*a by ring] at h9
  rw [H,eq_sub_of_add_eq h9,eq_sub_of_add_eq h8,eq_sub_of_add_eq h7,eq_sub_of_add_eq h6,eq_sub_of_add_eq h5,eq_sub_of_add_eq h4,eq_sub_of_add_eq h3,twice,Real.cos_two_mul]
  ring

theorem energy9 (S : Finset G) (pos : 0 < S.card) (a : G) :
    (∑ x, (differences S x : ℝ) * H (1-Real.cos (phase a x))) / (S.card:ℝ)^2 =
      102*(1-nu S a^2) + 110*(1-nu S (2*a)^2) + 120*(1-nu S (3*a)^2) +
      135*(1-nu S (4*a)^2) + 72*(1-nu S (9*a)^2) := by
  simp only [← energy S pos,← mul_div_assoc,← add_div,mul_sum,← sum_add_distrib]
  congr 1
  apply sum_congr rfl
  intro x _
  rw [expansion]
  ring

theorem heavy (u v w x y : ℝ)
    (h : 1996658/10000 ≤ 102*(1-u^2)+110*(1-v^2)+120*(1-w^2)+135*(1-x^2)+72*(1-y^2)) :
    u+v+w+x < 342827/100000 := by
  nlinarith only [h,sq_nonneg y,sq_nonneg (102*u-98981/1000),sq_nonneg (110*v-98981/1000),
    sq_nonneg (120*w-98981/1000),sq_nonneg (135*x-98981/1000)]

#print axioms expansion
#print axioms energy9
#print axioms heavy
end
end Queens.Ninth204

namespace Queens.Ninth204
noncomputable section
set_option maxHeartbeats 5000000
set_option maxRecDepth 8192

private theorem piece0 (z : ℝ) (hz : 17/100 ≤ z) (hu : z ≤ 251/400) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(17/100)
  let v := (251/400)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((573397724416373/488281250000000)*u^0*v^9 +
       (758857785473971671/1953125000000000)*u^1*v^8 +
       (3374263601562690969/976562500000000)*u^2*v^7 +
       (62480032729216116333/3906250000000000)*u^3*v^6 +
       (2224967560053298866519/62500000000000000)*u^4*v^5 +
       (10661835385289152139007/250000000000000000)*u^5*v^4 +
       (7327442128975363090791/250000000000000000)*u^6*v^3 +
       (723991587056142362787/62500000000000000)*u^7*v^2 +
       (78286522434669342890877/32000000000000000000)*u^8*v^1 +
       (27350693359419717037859/128000000000000000000)*u^9*v^0)/((251/400)-(17/100))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece1 (z : ℝ) (hz : 251/400 ≤ z) (hu : z ≤ 137/160) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(251/400)
  let v := (137/160)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((27350693359419717037859/128000000000000000000)*u^0*v^9 +
       (85064526193130997691737/51200000000000000000)*u^1*v^8 +
       (28288532650147109617299/5120000000000000000)*u^2*v^7 +
       (21008675462184810888237/2048000000000000000)*u^3*v^6 +
       (19064250706386946066797/1638400000000000000)*u^4*v^5 +
       (5427667300262770921119/655360000000000000)*u^5*v^4 +
       (478093773760767904071/131072000000000000)*u^6*v^3 +
       (49246368717561578193/52428800000000000)*u^7*v^2 +
       (10500602763063744411/83886080000000000)*u^8*v^1 +
       (222441630186731633/33554432000000000)*u^9*v^0)/((137/160)-(251/400))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece2 (z : ℝ) (hz : 137/160 ≤ z) (hu : z ≤ 2923/3200) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(137/160)
  let v := (2923/3200)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((222441630186731633/33554432000000000)*u^0*v^9 +
       (29048161265887128603/671088640000000000)*u^1*v^8 +
       (398159368364237307297/3355443200000000000)*u^2*v^7 +
       (11756093640420514984407/67108864000000000000)*u^3*v^6 +
       (396408410318149496466879/2684354560000000000000)*u^4*v^5 +
       (3711956172528586835028621/53687091200000000000000)*u^5*v^4 +
       (9340716942943774461000093/536870912000000000000000)*u^6*v^3 +
       (53067575714412810230875203/10737418240000000000000000)*u^7*v^2 +
       (2536130220943919185194255897/858993459200000000000000000)*u^8*v^1 +
       (13178458674749839384292224867/17179869184000000000000000000)*u^9*v^0)/((2923/3200)-(137/160))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece3 (z : ℝ) (hz : 2923/3200 ≤ z) (hu : z ≤ 1553/1600) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(2923/3200)
  let v := (1553/1600)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((13178458674749839384292224867/17179869184000000000000000000)*u^0*v^9 +
       (93244825863309362606687464833/8589934592000000000000000000)*u^1*v^8 +
       (73190281225311451777832426163/1073741824000000000000000000)*u^2*v^7 +
       (127025102760817476807151358517/536870912000000000000000000)*u^3*v^6 +
       (268041211055436887143979462061/536870912000000000000000000)*u^4*v^5 +
       (179805808486058996283287383671/268435456000000000000000000)*u^5*v^4 +
       (38683797582387245173464497127/67108864000000000000000000)*u^6*v^3 +
       (10370140231388160756486992313/33554432000000000000000000)*u^7*v^2 +
       (6321795107775295644320788443/67108864000000000000000000)*u^8*v^1 +
       (419134689757060060943995097/33554432000000000000000000)*u^9*v^0)/((1553/1600)-(2923/3200))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece4 (z : ℝ) (hz : 1553/1600 ≤ z) (hu : z ≤ 217/200) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(1553/1600)
  let v := (217/200)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((419134689757060060943995097/33554432000000000000000000)*u^0*v^9 +
       (624355189458165750145884897/4194304000000000000000000)*u^1*v^8 +
       (99832491485285184797279133/131072000000000000000000)*u^2*v^7 +
       (36065282381198358741792753/16384000000000000000000)*u^3*v^6 +
       (16276690267821513642905151/4096000000000000000000)*u^4*v^5 +
       (2387373085399933208389839/512000000000000000000)*u^5*v^4 +
       (114143709703258623784257/32000000000000000000)*u^6*v^3 +
       (6878992284476922048717/4000000000000000000)*u^7*v^2 +
       (950363445182552152113/2000000000000000000)*u^8*v^1 +
       (14358137049315758473/250000000000000000)*u^9*v^0)/((217/200)-(1553/1600))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece5 (z : ℝ) (hz : 217/200 ≤ z) (hu : z ≤ 1051/800) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(217/200)
  let v := (1051/800)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((14358137049315758473/250000000000000000)*u^0*v^9 +
       (600315356143549762971/1000000000000000000)*u^1*v^8 +
       (2678415216008893379013/1000000000000000000)*u^2*v^7 +
       (26753366694360502446291/4000000000000000000)*u^3*v^6 +
       (329450073775041371117919/32000000000000000000)*u^4*v^5 +
       (1296131062823010386045157/128000000000000000000)*u^5*v^4 +
       (1628972875824790554624057/256000000000000000000)*u^6*v^3 +
       (2524840442087689743759159/1024000000000000000000)*u^7*v^2 +
       (8785165389313325776285377/16384000000000000000000)*u^8*v^1 +
       (3291739957977376502310259/65536000000000000000000)*u^9*v^0)/((1051/800)-(217/200))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece6 (z : ℝ) (hz : 1051/800 ≤ z) (hu : z ≤ 617/400) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(1051/800)
  let v := (617/400)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((3291739957977376502310259/65536000000000000000000)*u^0*v^9 +
       (12055328843169736968221577/32768000000000000000000)*u^1*v^8 +
       (4584359832893844390687459/4096000000000000000000)*u^2*v^7 +
       (3797973038995334068784157/2048000000000000000000)*u^3*v^6 +
       (3940250747748626057916957/2048000000000000000000)*u^4*v^5 +
       (1567956352284817456199919/1024000000000000000000)*u^5*v^4 +
       (301805749739115487586391/256000000000000000000)*u^6*v^3 +
       (100283408905836947146113/128000000000000000000)*u^7*v^2 +
       (81671084764219472433771/256000000000000000000)*u^8*v^1 +
       (6956163257381990992673/128000000000000000000)*u^9*v^0)/((617/400)-(1051/800))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece7 (z : ℝ) (hz : 617/400 ≤ z) (hu : z ≤ 1417/800) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(617/400)
  let v := (1417/800)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((6956163257381990992673/128000000000000000000)*u^0*v^9 +
       (168750792501532203302457/256000000000000000000)*u^1*v^8 +
       (448602239855087870620857/128000000000000000000)*u^2*v^7 +
       (2708051623953134014074933/256000000000000000000)*u^3*v^6 +
       (20306148267105158662753599/1024000000000000000000)*u^4*v^5 +
       (48804872894142342151932399/2048000000000000000000)*u^5*v^4 +
       (37445126937141924835253733/2048000000000000000000)*u^6*v^3 +
       (35220326507990088931462857/4096000000000000000000)*u^7*v^2 +
       (73371626589933339684481257/32768000000000000000000)*u^8*v^1 +
       (16086202886829981535161073/65536000000000000000000)*u^9*v^0)/((1417/800)-(617/400))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece8 (z : ℝ) (hz : 1417/800 ≤ z) (hu : z ≤ 3017/1600) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(1417/800)
  let v := (3017/1600)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((16086202886829981535161073/65536000000000000000000)*u^0*v^9 +
       (287584224764542822080386457/131072000000000000000000)*u^1*v^8 +
       (563404220785988783860123257/65536000000000000000000)*u^2*v^7 +
       (2534998497675030801752540133/131072000000000000000000)*u^3*v^6 +
       (14399809016004603757240977999/524288000000000000000000)*u^4*v^5 +
       (26694124195783463027738935599/1048576000000000000000000)*u^5*v^4 +
       (16092730229159533766106497733/1048576000000000000000000)*u^6*v^3 +
       (12121011293953203515335807257/2097152000000000000000000)*u^7*v^2 +
       (20621815807220815615714344057/16777216000000000000000000)*u^8*v^1 +
       (3768543051054537165686297873/33554432000000000000000000)*u^9*v^0)/((3017/1600)-(1417/800))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

private theorem piece9 (z : ℝ) (hz : 3017/1600 ≤ z) (hu : z ≤ 2) : 491 ≤ H z := by
  rw [← sub_nonneg]
  let u := z-(3017/1600)
  let v := (2)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : H z - 491 =
      ((3768543051054537165686297873/33554432000000000000000000)*u^0*v^9 +
       (16618839565337523594327921/20971520000000000000000)*u^1*v^8 +
       (23971335695012033875419/10485760000000000000)*u^2*v^7 +
       (110657570316014437833/32768000000000000)*u^3*v^6 +
       (208687922355985131/81920000000000)*u^4*v^5 +
       (647429107122249/819200000000)*u^5*v^4 +
       (10144004301/64000000)*u^6*v^3 +
       (53214351/128000)*u^7*v^2 +
       (294519/800)*u^8*v^1 +
       (97)*u^9*v^0)/((2)-(3017/1600))^9 := by
    unfold H u v
    ring
  rw [eq]
  positivity

theorem far (z : ℝ) (hz : 17/100 ≤ z) (hu : z ≤ 2) : 491 ≤ H z := by
  rcases le_total z (251/400:ℝ) with l|hz
  · exact piece0 z hz l
  rcases le_total z (137/160:ℝ) with l|hz
  · exact piece1 z hz l
  rcases le_total z (2923/3200:ℝ) with l|hz
  · exact piece2 z hz l
  rcases le_total z (1553/1600:ℝ) with l|hz
  · exact piece3 z hz l
  rcases le_total z (217/200:ℝ) with l|hz
  · exact piece4 z hz l
  rcases le_total z (1051/800:ℝ) with l|hz
  · exact piece5 z hz l
  rcases le_total z (617/400:ℝ) with l|hz
  · exact piece6 z hz l
  rcases le_total z (1417/800:ℝ) with l|hz
  · exact piece7 z hz l
  rcases le_total z (3017/1600:ℝ) with l|hz
  · exact piece8 z hz l
  exact piece9 z hz hu

private theorem der (z : ℝ) (hz : 0 ≤ z) (hu : z ≤ 17/100) : 0 ≤ deriv H z := by
  let u := z-(0)
  let v := (17/100)-z
  have hp : 0 ≤ u := sub_nonneg.mpr hz
  have hq : 0 ≤ v := sub_nonneg.mpr hu
  have eq : deriv H z =
      ((9614)*u^0*v^8 +
       (240366/5)*u^1*v^7 +
       (63965266/625)*u^2*v^6 +
       (3835021493/31250)*u^3*v^5 +
       (7360200534/78125)*u^4*v^4 +
       (500724679178/9765625)*u^5*v^3 +
       (8222665111229/390625000)*u^6*v^2 +
       (145921883932323/24414062500)*u^7*v^1 +
       (4033964302704821/4882812500000)*u^8*v^0)/((17/100)-(0))^8 := by
    unfold H u v
    simp (disch := fun_prop)
    ring
  rw [eq]
  positivity

theorem rising (x y : ℝ) (lo : 0 ≤ x) (le : x ≤ y) (hi : y ≤ 17/100) : H x ≤ H y := by
  have diff : Differentiable ℝ H := by unfold H; fun_prop
  have mon : MonotoneOn H (Set.Icc 0 (17/100)) :=
    monotoneOn_of_deriv_nonneg (convex_Icc _ _) diff.continuous.continuousOn diff.differentiableOn
      (fun z hz => der z (interior_subset hz).1 (interior_subset hz).2)
  exact mon ⟨lo,le.trans hi⟩ ⟨lo.trans le,hi⟩ le

theorem minor (x z : ℝ) (hu : x ≤ 2) (hz : z ≤ 1683/10000) (lo : 0 ≤ z) (h : z ≤ x) :
    H z ≤ H x := by
  rcases le_total (17/100:ℝ) x with high|low
  · exact (rising _ _ lo hz (by norm_num)).trans
      ((show H (1683/10000) ≤ 491 by norm_num [H]).trans (far x high hu))
  exact rising _ _ lo h low

theorem rad_bound (i : ℕ) (h : i ≤ 200000) : 0 ≤ radius i ∧ radius i ≤ 937/10000 := by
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

theorem cut_max (i : ℕ) (h : i ≤ 200000) : cutoff i ≤ 1683/10000 :=
  (cut_mono i 200000 h le_rfl).trans (by norm_num [cutoff,radius])

theorem cut_nonneg (i : ℕ) (h : i ≤ 200000) : 0 ≤ cutoff i := by
  have u := cut_mono 0 i (Nat.zero_le i) h
  simpa [cutoff,radius] using u

theorem taylor (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 937/10000) :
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
end Queens.Ninth204

namespace Queens.Ninth204
open Finset Mask173 Prefix183
open Layer186 (phase value)
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def window (a : G) (i : ℕ) : Finset G :=
  univ.filter (fun x => 1-Real.cos (phase a x) < 1-Real.cos (2*Real.pi*radius (i+1)))

def delta (i : ℕ) := H (cutoff (i+1)) - H (cutoff i)
theorem delta_pos (i : ℕ) (hi : i ∈ range 200000) : 0 ≤ delta i :=
  sub_nonneg.mpr (rising _ _ (cut_nonneg _ (le_of_lt (mem_range.mp hi)))
    (cut_mono i (i+1) (by omega) (mem_range.mp hi))
    ((cut_max _ (mem_range.mp hi)).trans (by norm_num)))

theorem pointwise (a x : G) (n : ℕ) (hn : n ≤ 200000) :
    ∑ i ∈ range n, (if x ∈ window a i then 0 else delta i) ≤ H (1-Real.cos (phase a x)) := by
  have hx : 1-Real.cos (phase a x) ≤ 2 := by linarith only [Real.neg_one_le_cos (phase a x)]
  have zero : cutoff 0 = 0 := by norm_num [cutoff,radius]
  have base : H (cutoff 0) = 0 := by norm_num [zero,H]
  induction n with
  | zero =>
      rw [sum_range_zero,← base]
      exact minor _ _ hx (cut_max 0 (by decide)) (cut_nonneg _ (by decide)) (by rw [zero];exact sub_nonneg.mpr (Real.cos_le_one _))
  | succ n ih =>
      have small : n < 200000 := hn
      rw [sum_range_succ]
      split
      · rw [add_zero]; exact ih (by omega)
      · rename_i outside
        have rad := rad_bound (n+1) hn
        have t := taylor (radius (n+1)) rad.1 rad.2
        have h : cutoff (n+1) ≤ 1-Real.cos (phase a x) := by
          rw [cutoff,show (6.28318:ℝ) = 628318/100000 by norm_num]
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
        rw [sum_range_sub (fun i => H (cutoff i)),base,sub_zero] at p
        unfold delta
        linarith only [p,minor _ _ hx (cut_max (n+1) hn) (cut_nonneg _ hn) h]

theorem enough (rough : 10000 < N.minFac) (a : G) (ha : a ≠ 0) :
    1996658/10000 ≤ value (range 200000) (window a) delta := by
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
      exact (mul_le_mul_of_nonneg_right arc (by norm_num : (0:ℝ) ≤ 112136/1000000)).trans (by linarith only [hr.1])
  · norm_num

#print axioms delta_pos
#print axioms pointwise
#print axioms enough
end
end Queens.Ninth204

namespace Queens.Ninth204
open Finset Mask173 Prefix183
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- No activity hypothesis or generator hypothesis. -/
theorem peak (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N)
    (a : G) (ha : a ≠ 0) :
    nu S a + nu S (2*a) + nu S (3*a) + nu S (4*a) < 342827/100000 := by
  have pos : 0 < S.card := by have := NeZero.pos N; omega
  apply heavy _ _ _ _ (nu S (9*a))
  rw [← energy9 S pos a]
  have den : (560684:ℝ)*N ≤ 5000001*S.card := by exact_mod_cast dense
  have h := layers S 10000 (560684/5000001) (by decide) rough.le (by norm_num)
    (by linarith only [den]) small (range 200000) (window a) delta
    (fun x => H (1 - Real.cos (Layer186.phase a x))) delta_pos
    (fun x => pointwise a x 200000 le_rfl)
  exact (enough rough a ha).trans (by simpa only [Layer186.value,Nat.cast_ofNat] using h)

#print axioms peak
end
end Queens.Ninth204
