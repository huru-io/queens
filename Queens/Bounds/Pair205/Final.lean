import Queens.Bounds.Grid198.Arc
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

namespace Queens.Pair205
open Finset
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 16384
def H (z : ℝ) := 5373*z - 2176*z^2
theorem rising (x y : ℝ) (_ : 0 ≤ x) (h : x ≤ y) (hy : y ≤ 1/4) : H x ≤ H y := by
  unfold H
  have g : 0 ≤ 5373 - 2176*(x+y) := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr h) g]

theorem minor (x z : ℝ) (hu : x ≤ 2) (hz : z ≤ 1/4) (_ : 0 ≤ z) (h : z ≤ x) : H z ≤ H x := by
  unfold H
  have g : 0 ≤ 5373 - 2176*(x+z) := by linarith
  linarith only [mul_nonneg (sub_nonneg.mpr h) g]

def radius (i : ℕ) : ℝ := (i:ℝ)*1120/2000000000
def cutoff (i : ℕ) : ℝ := (6.28318 * radius i)^2/2 - (6.28318 * radius i)^4/24
theorem rad_bound (i : ℕ) (h : i ≤ 200000) : 0 ≤ radius i ∧ radius i ≤ 1120/10000 := by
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

theorem cut_max (i : ℕ) (h : i ≤ 200000) : cutoff i ≤ 1/4 :=
  (cut_mono i 200000 h le_rfl).trans (by norm_num [cutoff,radius])

theorem cut_nonneg (i : ℕ) (h : i ≤ 200000) : 0 ≤ cutoff i := by
  have u := cut_mono 0 i (Nat.zero_le i) h
  simpa [cutoff,radius] using u

theorem taylor (r : ℝ) (lo : 0 ≤ r) (hi : r ≤ 1120/10000) :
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

def primitive (x : ℝ) : ℝ :=
  0
  + (341769177653113372018150634076871499864915655124798319828904662871071053700554841664481508436457/6175669612130150198936462402343750000000000000000000000000000000000000000000000000000000000000000000000000000) * x^1
  + (68406082158876049270968436755409427627835915938598414704224655739286371778624471575340140858280925821/2058556537376716732978820800781250000000000000000000000000000000000000000000000000000000000000000000000000000) * x^2
  - (205061506592085716047813125306219799112465745386856626277976140676384676356804841664481508436457/926350441819522529840469360351562500000000000000000000000000000000000000000000000000000000000000000000000000) * x^3
  + (20390123087269861082741325297139446139927857254670930437656113945978852739984349079897131/68618551245890557765960693359375000000000000000000000000000000000000000000000000000000000000000000000000000) * x^4
  + (2902571158971067991107026900732582281920636282257961469450961841383891651370559055199/3087834806065075099468231201171875000000000000000000000000000000000000000000000000000000000000000000000000000) * x^5
  - (612401754303119023211052905295646849188804119686824584664469179890443559279917/343092756229452788829803466796875000000000000000000000000000000000000000000000000000000000000000000000000000) * x^6
  - (454609259348455671477737006506827524870256089016200554841664481508436457/308783480606507509946823120117187500000000000000000000000000000000000000000000000000000000000000000000000000) * x^7
  + (64421117561367068788438178158443641163621194787761765857123187742373/20585565373767167329788208007812500000000000000000000000000000000000000000000000000000000000000000000000000000) * x^8
  + (182396971464356907033998544264798600575554841664481508436457/231587610454880632460117340087890625000000000000000000000000000000000000000000000000000000000000000000000000) * x^9
  - (455643698501646186236030712869967808219953047239691393/257319567172089591622352600097656250000000000000000000000000000000000000000000000000000000000000000000000000) * x^10

theorem step_sum (i : ℕ) :
    primitive ((i+1:ℕ):ℝ) - primitive i =
      (H (cutoff (i+1)) - H (cutoff i)) *
        ((1 - (radius (i+1) + 1/20000)/(112136/1000000))^2 - 1/1000000) := by
  unfold primitive H cutoff radius
  push_cast
  ring

theorem numerical : 20968/100 ≤ ∑ i ∈ range 200000,
    (H (cutoff (i+1)) - H (cutoff i)) *
      ((1 - (radius (i+1) + 1/20000)/(112136/1000000))^2 - 1/1000000) := by
  simp_rw [← step_sum]
  rw [sum_range_sub (fun i => primitive i)]
  norm_num [primitive]

open Finset Mask173 Prefix183
open Layer186 (phase value)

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

open scoped Real
theorem full_arc (rough : 10000 < N.minFac) (a : G) (ha : a ≠ 0) (r : ℝ)
    (hr : 0 ≤ r) :
    (((univ.filter (fun x => 1 - Real.cos (phase a x) < 1 - Real.cos (2*π*r))).card:ℝ)/N)
      ≤ 2*r+1/10000 := by
  let g := Nat.gcd N a.val
  let d := addOrderOf a
  have gp : 0 < g := Nat.gcd_pos_of_pos_left a.val (NeZero.pos N)
  have dp : 0 < d := addOrderOf_pos a
  have dg : g*d=N := by
    have cast : (a.val:G) = a := by simp
    have ar : d=N/g := by
      have t := ZMod.addOrderOf_coe a.val (NeZero.ne N)
      rw [cast] at t
      exact t
    rw [ar]
    exact Nat.mul_div_cancel' (Nat.gcd_dvd_left _ _)
  have big : 10000 < d := by
    have d1 : d ≠ 1 := by
      intro h
      have t : d ∣ 1 := h ▸ dvd_refl _
      have s := addOrderOf_dvd_iff_nsmul_eq_zero.mp (show addOrderOf a ∣ 1 from t)
      exact ha (by simpa using s)
    exact rough.trans_le (Nat.minFac_le_of_dvd (by omega : 2 ≤ d) ⟨g,by rw [mul_comm,dg]⟩)
  have nn : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have gn : (0:ℝ) < g := by exact_mod_cast gp
  have dgn : (g:ℝ)*d=N := by exact_mod_cast dg
  let m := ⌊r*(d:ℝ)⌋₊
  have slot (x : G) (hx : ((x*a).val:ℝ)/N ≤ r) :
      ∃ k : ℕ, k ≤ m ∧ x*a = (g:G)*k := by
    have div : g ∣ (x*a).val := by
      rw [ZMod.val_mul,Nat.dvd_mod_iff (show g ∣ N from Nat.gcd_dvd_left _ _)]
      exact dvd_mul_of_dvd_right (Nat.gcd_dvd_right _ _) _
    obtain ⟨k,hk⟩ := div
    refine ⟨k,Nat.le_floor ?_,?_⟩
    · rw [div_le_iff₀ nn,hk,Nat.cast_mul,← dgn] at hx
      exact (mul_le_mul_iff_right₀ gn).mp (by nlinarith only [hx])
    · rw [← Nat.cast_mul,← hk];simp
  let F := univ.filter (fun x => 1 - Real.cos (phase a x) < 1 - Real.cos (2*π*r))
  have rep : ∀ x ∈ F, ∃ k : ℤ, k ∈ Icc (-(m:ℤ)) m ∧ x*a = (g:G)*k := by
    intro x hx
    rcases Grid198.left_or_right (x*a) r hr (mem_filter.mp hx).2 with h|h
    · obtain ⟨k,hk,e⟩ := slot x h
      exact ⟨k,mem_Icc.mpr (by omega),by simpa using e⟩
    · obtain ⟨k,hk,e⟩ := slot (-x) (by rw [neg_mul];exact h)
      refine ⟨-(k:ℤ),mem_Icc.mpr (by omega),?_⟩
      rw [neg_mul] at e
      rw [Int.cast_neg,Int.cast_natCast,mul_neg,← e,neg_neg]
  choose! k hk eq using rep
  have bound : #F ≤ #(Icc (-(m:ℤ)) (m:ℤ) ×ˢ range g) := by
    apply card_le_card_of_injOn (fun x => (k x,x.val/d))
    · intro x hx
      exact mem_product.mpr ⟨hk x hx,mem_range.mpr ((Nat.div_lt_iff_lt_mul dp).mpr
        (dg.symm ▸ ZMod.val_lt x))⟩
    · intro x hx y hy e
      obtain ⟨a1,a2⟩ := Prod.mk.inj e
      exact Grid198.fiber_inj a x y (by rw [eq x hx,eq y hy,a1]) a2
  rw [card_product,Int.card_Icc,card_range] at bound
  have cnt : #F ≤ (2*m+1)*g := by
    have e : ((m:ℤ)+1 - -(m:ℤ)).toNat=2*m+1 := by omega
    rwa [e] at bound
  have rc : (#F:ℝ) ≤ (2*(m:ℝ)+1)*g := by exact_mod_cast cnt
  have mf : (m:ℝ) ≤ r*d := Nat.floor_le (by positivity)
  have bd : (10000:ℝ) ≤ d := by exact_mod_cast big.le
  rw [div_le_iff₀ nn,← dgn]
  exact rc.trans (by nlinarith only [mul_le_mul_of_nonneg_right mf gn.le,
    mul_le_mul_of_nonneg_right bd gn.le])

#print axioms full_arc

theorem enough (rough : 10000 < N.minFac) (a : G) (ha : a ≠ 0) :
    20968/100 ≤ value (range 200000) (window a) delta := by
  apply numerical.trans
  refine sum_le_sum fun i hi => ?_
  have hr := rad_bound (i+1) (mem_range.mp hi)
  have arc : ((window a i).card:ℝ)/N ≤ 2*radius (i+1)+1/10000 :=
    full_arc rough a ha _ hr.1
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


theorem edge (S : Finset G) (rough : 10000 < N.minFac)
    (dense : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N)
    (a : G) (ha : a ≠ 0) :
    101065/1000000 ≤ Chain178.c (nu S a) + Chain178.c (nu S (2*a)) := by
  have pos : 0 < S.card := by have := NeZero.pos N; omega
  have den : (560684:ℝ)*N ≤ 5000001*S.card := by exact_mod_cast dense
  have h := layers S 10000 (560684/5000001) (by decide) rough.le (by norm_num)
    (by linarith only [den]) small (range 200000) (window a) delta
    (fun x => H (1 - Real.cos (phase a x))) delta_pos
    (fun x => pointwise a x 200000 le_rfl)
  have eq (x : G) : H (1-Real.cos (phase a x)) = 1000 * Layer186.cost (phase a x) := by
    rw [H,Layer186.cost,Real.cos_two_mul]
    ring
  simp_rw [eq,show ∀ a b : ℝ, a*(1000*b) = 1000*(a*b) from fun a b => by ring,← mul_sum] at h
  rw [mul_div_assoc,Layer186.pair S pos a] at h
  have c := (enough rough a ha).trans (by simpa only [value,Nat.cast_ofNat] using h :
    value (range 200000) (window a) delta ≤ 1000 * ((1021/1000)*(1-nu S a^2)+(1088/1000)*(1-nu S (2*a)^2)))
  have ub (k : G) : nu S k ≤ 1 := by
    refine (Arc175.nu_le S pos k).trans ?_
    rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  rcases Chain178.splitCut (nu S a) with x|x <;> rcases Chain178.splitCut (nu S (2*a)) with y|y
  · linarith only [x,y]
  · linarith only [x,y,ub (2*a)]
  · linarith only [x,y,ub a]
  · linarith only [x,y,c,sq_nonneg (1021*nu S a-1000),sq_nonneg (1088*nu S (2*a)-1000)]

#print axioms numerical
#print axioms enough
#print axioms edge
end
end Queens.Pair205
