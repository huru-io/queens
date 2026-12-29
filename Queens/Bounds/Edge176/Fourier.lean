import Queens.Bounds.Mask173.Transform
import Queens.Bounds.Links168.One
import Queens.Bounds.Links168.Charges

namespace Queens.Edge176
open Mask173 Finset ZMod Endpoint168
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem translateNeg (g : G → ℝ) (s k : G) :
    coeff (fun x => g (x+s)) (-k) = stdAddChar (-(s*k)) * coeff g (-k) := by
  rw [coeff,dft_apply,coeff,dft_apply,mul_sum]
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun x : G =>
    stdAddChar (-(s*k)) * (stdAddChar (-(x * -k)) • (g x : ℂ)))]
  apply sum_congr rfl
  intro x _
  simp only [Equiv.coe_addRight,mul_neg,neg_neg,smul_eq_mul,← mul_assoc,
    ← AddChar.map_add_eq_mul]
  rw [show -(s*k)+(x+s)*k=x*k by ring]

def corr (S : Finset G) (f g : G → ℝ) (k : G) : ℂ :=
  coeff f k * coeff (mask S) k * coeff g (-k)

theorem mask_sum (S : Finset G) (k : G) :
    coeff (mask S) k = ∑ a ∈ S, stdAddChar (-(a*k)) := by
  rw [coeff,dft_apply]
  let f := fun j : G => stdAddChar (-(j*k)) • (mask S j : ℂ)
  have e : ∑ j ∈ S, f j = ∑ j, f j := by
    apply sum_subset (subset_univ S)
    intro j _ h
    simp [f,mask,h]
  refine e.symm.trans ?_
  apply sum_congr rfl
  intro a ha
  simp [f,mask,ha,smul_eq_mul]

theorem cross (S : Finset G) (f g : G → ℝ) :
    ∑ k, (corr S f g k).re = (N:ℝ) * ∑ s ∈ S, ∑ x, f x * g (x+s) := by
  have e : (∑ k, corr S f g k) = (N:ℂ) * ∑ s ∈ S, ∑ x, (f x:ℂ) * g (x+s) := by
    simp only [corr,mask_sum,mul_sum,sum_mul]
    rw [sum_comm]
    apply sum_congr rfl
    intro s _
    have h := mixed f (fun x => g (x+s))
    simp_rw [translateNeg,← mul_assoc] at h
    simpa only [mul_sum] using h
  have t := congrArg Complex.re e
  simpa [Complex.re_sum,Complex.mul_re] using t

theorem energy (S : Finset G) (f g : G → ℝ) :
    (N:ℝ) * (∑ s ∈ S, distSq f g s) =
      ∑ k, ((#S:ℝ) * (‖coeff f k‖^2 + ‖coeff g k‖^2) - 2*(corr S f g k).re) := by
  have h (s : G) : distSq f g s =
      (∑ x, (f x)^2) + (∑ x, (g x)^2) - 2*∑ x, f x * g (x+s) := by
    rw [← translate (fun x => (g x)^2) s]
    unfold distSq
    rw [← sum_add_distrib,mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => by ring
  simp_rw [h]
  rw [sum_sub_distrib,sum_const,nsmul_eq_mul,← mul_sum,sum_sub_distrib,
    ← mul_sum,← mul_sum,sum_add_distrib,parseval,parseval,cross]
  ring

#print axioms translateNeg
#print axioms cross
#print axioms energy
end
end Queens.Edge176


namespace Queens.Edge176
open Mask173 Finset ZMod Endpoint168 Links168 Audit168 Torus21
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def term (d μ x y : ℝ) := min (1-μ) d * (x^2+y^2) + (1-d) * (x-y)^2

theorem mismatch (d x y μ : ℝ) (hx : 0 ≤ x) (hy : 0 ≤ y) :
    term d μ x y ≤ x^2+y^2-2*μ*x*y := by
  unfold term
  rcases le_total (1-μ) d with e|e
  · rw [min_eq_left e]
    linarith only [mul_le_mul_of_nonneg_right e (sq_nonneg (x-y))]
  · rw [min_eq_right e]
    linarith only [mul_le_mul_of_nonneg_right e (mul_nonneg hx hy)]

theorem single (δ : ℝ) (S : Finset G) (hs : 0 < #S) (f g : G → ℝ) (k : G) :
    (#S:ℝ) * term δ (nu S k) ‖coeff f k‖ ‖coeff g k‖ ≤
      (#S:ℝ) * (‖coeff f k‖^2 + ‖coeff g k‖^2) - 2*(corr S f g k).re := by
  have b : (corr S f g k).re ≤ ‖coeff f k‖ * ‖coeff (mask S) k‖ * ‖coeff g k‖ := by
    apply (Complex.re_le_norm _).trans_eq
    rw [corr,norm_mul,norm_mul,Mask173.reflect,Complex.norm_conj]
  have a := mismatch δ _ _ (nu S k) (norm_nonneg (coeff f k)) (norm_nonneg (coeff g k))
  apply (mul_le_mul_of_nonneg_left a (Nat.cast_nonneg (α:=ℝ) #S)).trans
  have p : (#S:ℝ)*nu S k = ‖coeff (mask S) k‖ := mul_div_cancel₀ _ (by positivity)
  rw [← p] at b
  linarith only [b]

theorem spectral (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) (S : Finset G) (hs : 0 < #S) (f g : G → ℝ) :
    (#S:ℝ) * (∑ k ∈ univ.erase (0:G), term δ (nu S k) ‖coeff f k‖ ‖coeff g k‖) ≤
    (N:ℝ) * ∑ s ∈ S, distSq f g s := by
  let F := fun k => term δ (nu S k) ‖coeff f k‖ ‖coeff g k‖
  have z : 0 ≤ F 0 := by
    have e : nu S 0 = 1 := by rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
    unfold F term
    rw [e,sub_self,min_eq_left lo,zero_mul,zero_add]
    exact mul_nonneg (sub_nonneg.mpr hi) (sq_nonneg _)
  have l : (∑ k ∈ univ.erase (0:G), F k) ≤ ∑ k, F k :=
    (le_add_of_nonneg_right z).trans_eq (sum_erase_add univ F (mem_univ _))
  apply (mul_le_mul_of_nonneg_left l (Nat.cast_nonneg (α:=ℝ) #S)).trans
  rw [mul_sum,energy]
  exact sum_le_sum (fun k _ => single δ S hs f g k)

/-- For odd `N` and `0 ≤ δ ≤ 1`, any nonempty subset of the deleted labels of the
given family can be reused in links satisfying the coordinate hypotheses below. -/
theorem physical (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {R : Keep} {a b c : Kind} (odd : Odd (N:ℤ)) (ne : a ≠ c) (y : Vec)
    (L T : ℤ → G) (hl : Set.InjOn L (axis N)) (ht : Set.InjOn T (axis N))
    (law : ∀ p : Point, L (atLine N a p) + T (atLine N c p) = castTo N (atLine N b p))
    (D : Finset ℤ) (sub : D ⊆ axis N \ R c) (nz : 0 < #D) :
    (#D:ℝ) * (∑ k ∈ univ.erase (0:G),
      term δ (nu (D.image T) k) ‖coeff (liftFn N L (y a)) k‖ ‖coeff (liftFn N (castTo N) (y b)) k‖) ≤
    (N:ℝ) * loss N R y a b c := by
  have d : D ⊆ axis N := sub.trans sdiff_subset
  have eq : #(D.image T) = #D := card_image_of_injOn (ht.mono d)
  have e := spectral δ lo hi (D.image T) (by rwa [eq]) (liftFn N L (y a)) (liftFn N (castTo N) (y b))
  rw [eq,converted odd ne y L T hl ht law D d] at e
  apply e.trans
  apply mul_le_mul_of_nonneg_left _ (Nat.cast_nonneg _)
  apply sum_le_sum
  intro p _
  unfold edge
  by_cases hm : atLine N c p ∈ D
  · simp [hm,(mem_sdiff.mp (sub hm)).2]
  · simp only [ite_eq_right hm]
    split <;> simp [sq_nonneg]

#print axioms single
#print axioms spectral
#print axioms physical
end
end Queens.Edge176


namespace Queens.Edge176
open Mask173 Finset ZMod Endpoint168 Links168 Audit168 Torus21
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem lift_coeff (u : ℤ) (inj : Set.InjOn (Scale N u) (axis N)) (f : ℤ → ℝ) (k : G) :
    coeff (liftFn N (Scale N u) f) k =
      coeff (liftFn N (castTo N) f) ((u : G)*k) := by
  have idx (L : ℤ → G) (h : Set.InjOn L (axis N)) (j : G) :
      coeff (liftFn N L f) j =
      ∑ a ∈ axis N, stdAddChar (-(L a*j)) • (f a:ℂ) := by
    have full : (axis N).image L = univ := by
      refine eq_of_subset_of_card_le (subset_univ _) ?_
      rw [card_image_of_injOn h,card_axis,card_univ,ZMod.card]
    rw [coeff,dft_apply,← full,sum_image h]
    apply sum_congr rfl
    intro a ha
    rw [lift_apply h f ha]
  rw [idx _ inj,idx _ (castInj N)]
  apply sum_congr rfl
  intro a _
  rw [show Scale N u a*k = castTo N a*(u*k) by unfold Scale castTo;ring]

theorem scale_mask (D : Finset ℤ) (d : D ⊆ axis N) (u : ℤ)
    (inj : Set.InjOn (Scale N u) (axis N)) (k : G) :
    nu (D.image (Scale N u)) k = nu (D.image (castTo N)) ((u : G)*k) := by
  have i := inj.mono (show (D : Set ℤ) ⊆ axis N from d)
  have j := (castInj N).mono (show (D : Set ℤ) ⊆ axis N from d)
  rw [nu,nu,mask_sum,mask_sum,sum_image i,sum_image j,card_image_of_injOn i,card_image_of_injOn j]
  congr 2
  apply sum_congr rfl
  intro a _
  rw [show Scale N u a*k = castTo N a*(u*k) by unfold Scale castTo;ring]

theorem sign (f : G → ℝ) (u i : ℤ) (h : u=i ∨ u= -i) (k : G) :
    ‖coeff f ((u:G)*k)‖ = ‖coeff f ((i:G)*k)‖ := by
  rcases h with rfl|rfl
  · rfl
  · rw [Int.cast_neg,neg_mul,Mask173.reflect,Complex.norm_conj]

def X (N : ℕ) [NeZero N] (y : Vec) (a : Kind) (k : ZMod N) :=
  ‖coeff (liftFn N (castTo N) (y a)) k‖

def mu (N : ℕ) [NeZero N] (D : Keep) (c : Kind) (k : ZMod N) :=
  nu ((D c).image (castTo N)) k

def flux (δ : ℝ) (N : ℕ) [NeZero N] (D : Keep) (y : Vec) (a b c : Kind) (i j : ℤ) :=
  ∑ k ∈ univ.erase (0 : ZMod N),
    term δ (mu N D c (j*k)) (X N y a (i*k)) (X N y b k)

theorem scaled (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {R D : Keep} {a b c : Kind} {q : ℕ}
    (odd : Odd (N:ℤ)) (y : Vec) (ne : a ≠ c)
    (sub : ∀ t, D t ⊆ axis N \ R t) (card : ∀ t, #(D t) = q) (nz : 0 < q)
    (u v i j : ℤ) (su : u=i ∨ u= -i) (sv : v=j ∨ v= -j)
    (hl : Set.InjOn (Scale N u) (axis N)) (ht : Set.InjOn (Scale N v) (axis N))
    (law : ∀ p : Point, Scale N u (atLine N a p) + Scale N v (atLine N c p) = castTo N (atLine N b p)) :
    (q:ℝ) * flux δ N D y a b c i j ≤ (N:ℝ) * loss N R y a b c := by
  have e := physical δ lo hi odd ne y _ _ hl ht law _ (sub c) (by rwa [card c])
  rw [card c] at e
  apply le_trans (le_of_eq _) e
  congr 1
  apply sum_congr rfl
  intro k _
  rw [lift_coeff u hl,scale_mask _ ((sub c).trans sdiff_subset) v ht, sign _ u i su]
  unfold mu nu X
  rw [sign _ v j sv]

#print axioms lift_coeff
#print axioms scale_mask
#print axioms scaled
end
end Queens.Edge176


namespace Queens.Edge176
open Finset Links168 Audit168 Torus21 Torus21.Kind
noncomputable section

def twelve (δ : ℝ) (N : ℕ) [NeZero N] (D : Keep) (y : Vec) :=
  flux δ N D y col plus row 1 1 +
  flux δ N D y col minus row 1 1 +
  flux δ N D y plus minus row 1 2 +
  flux δ N D y row plus col 1 1 +
  flux δ N D y row minus col 1 1 +
  flux δ N D y plus minus col 1 2 +
  flux δ N D y row col plus 1 1 +
  flux δ N D y row minus plus 2 1 +
  flux δ N D y col minus plus 2 1 +
  flux δ N D y row col minus 1 1 +
  flux δ N D y row plus minus 2 1 +
  flux δ N D y col plus minus 2 1

set_option maxHeartbeats 1200000 in
theorem payable (δ : ℝ) (lo : 0 ≤ δ) (hi : δ ≤ 1) {N : ℕ} [NeZero N] {R D : Keep} {q : ℕ}
    (odd : Odd (N:ℤ)) (y : Vec) (sub : ∀ t, D t ⊆ axis N \ R t)
    (card : ∀ t, #(D t) = q) (nz : 0 < q) :
    (q:ℝ) * twelve δ N D y ≤ (N:ℝ) * charges N R y := by
  have e0 := scaled δ lo hi (a := col) (b := plus) (c := row)
    odd y (by decide) sub card nz (1) (1) 1 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_one]
      ring)
  have e1 := scaled δ lo hi (a := col) (b := minus) (c := row)
    odd y (by decide) sub card nz (-1) (1) 1 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_sub,Int.cast_neg,Int.cast_one]
      ring)
  have e2 := scaled δ lo hi (a := plus) (b := minus) (c := row)
    odd y (by decide) sub card nz (-1) (2) 1 2 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  have e3 := scaled δ lo hi (a := row) (b := plus) (c := col)
    odd y (by decide) sub card nz (1) (1) 1 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_one]
      ring)
  have e4 := scaled δ lo hi (a := row) (b := minus) (c := col)
    odd y (by decide) sub card nz (1) (-1) 1 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_sub,Int.cast_neg,Int.cast_one]
      ring)
  have e5 := scaled δ lo hi (a := plus) (b := minus) (c := col)
    odd y (by decide) sub card nz (1) (-2) 1 2 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  have e6 := scaled δ lo hi (a := row) (b := col) (c := plus)
    odd y (by decide) sub card nz (-1) (1) 1 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_neg,Int.cast_one]
      ring)
  have e7 := scaled δ lo hi (a := row) (b := minus) (c := plus)
    odd y (by decide) sub card nz (2) (-1) 2 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  have e8 := scaled δ lo hi (a := col) (b := minus) (c := plus)
    odd y (by decide) sub card nz (-2) (1) 2 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  have e9 := scaled δ lo hi (a := row) (b := col) (c := minus)
    odd y (by decide) sub card nz (1) (-1) 1 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_sub,Int.cast_neg,Int.cast_one]
      ring)
  have e10 := scaled δ lo hi (a := row) (b := plus) (c := minus)
    odd y (by decide) sub card nz (2) (-1) 2 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  have e11 := scaled δ lo hi (a := col) (b := plus) (c := minus)
    odd y (by decide) sub card nz (2) (1) 2 1 (by decide) (by decide)
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_ofNat]
      ring)
  simp only [twelve, charges, mul_add]
  exact add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add (add_le_add e0 e1) e2) e3) e4) e5) e6) e7) e8) e9) e10) e11

#print axioms payable
end
end Queens.Edge176
