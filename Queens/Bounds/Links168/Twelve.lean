import Queens.Bounds.Links168.One
import Queens.Bounds.Links168.Charges
import Mathlib.Data.Fin.VecNotation

namespace Queens.Links168
open Finset Torus21 Torus21.Kind Audit168 Endpoint168
noncomputable section

variable {N n k h : ℕ} {R : Keep} {a b c : Kind}

variable [NeZero N]

set_option maxHeartbeats 1200000 in
/-- The twelve choices are displayed in the order of the physical charges.
Grouping by deleted family makes each endpoint occur six times. -/
theorem bundle (odd : Odd (N:ℤ)) (del : ∀ a, k ≤ #(axis N \ R a))
    (y : Vec) (zero : ZeroOut R y) :
    ∃ P : Fin 12 → Pair N k, (∑ i, (P i).mass) = 6 * mass4 N y ∧
      (∑ i, (P i).energy) ≤ charges N R y := by
  obtain ⟨p0,m0,e0⟩ := one (a := col) (b := plus) (c := row)
    odd del y zero (by decide) (Scale N (1)) (Scale N (1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_one]
      ring)
  obtain ⟨p1,m1,e1⟩ := one (a := col) (b := minus) (c := row)
    odd del y zero (by decide) (Scale N (-1)) (Scale N (1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_sub,Int.cast_neg,Int.cast_one]
      ring)
  obtain ⟨p2,m2,e2⟩ := one (a := plus) (b := minus) (c := row)
    odd del y zero (by decide) (Scale N (-1)) (Scale N (2))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  obtain ⟨p3,m3,e3⟩ := one (a := row) (b := plus) (c := col)
    odd del y zero (by decide) (Scale N (1)) (Scale N (1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_one]
      ring)
  obtain ⟨p4,m4,e4⟩ := one (a := row) (b := minus) (c := col)
    odd del y zero (by decide) (Scale N (1)) (Scale N (-1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_sub,Int.cast_neg,Int.cast_one]
      ring)
  obtain ⟨p5,m5,e5⟩ := one (a := plus) (b := minus) (c := col)
    odd del y zero (by decide) (Scale N (1)) (Scale N (-2))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  obtain ⟨p6,m6,e6⟩ := one (a := row) (b := col) (c := plus)
    odd del y zero (by decide) (Scale N (-1)) (Scale N (1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_neg,Int.cast_one]
      ring)
  obtain ⟨p7,m7,e7⟩ := one (a := row) (b := minus) (c := plus)
    odd del y zero (by decide) (Scale N (2)) (Scale N (-1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  obtain ⟨p8,m8,e8⟩ := one (a := col) (b := minus) (c := plus)
    odd del y zero (by decide) (Scale N (-2)) (Scale N (1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  obtain ⟨p9,m9,e9⟩ := one (a := row) (b := col) (c := minus)
    odd del y zero (by decide) (Scale N (1)) (Scale N (-1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_sub,Int.cast_neg,Int.cast_one]
      ring)
  obtain ⟨p10,m10,e10⟩ := one (a := row) (b := plus) (c := minus)
    odd del y zero (by decide) (Scale N (2)) (Scale N (-1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_neg,Int.cast_one,Int.cast_ofNat]
      ring)
  obtain ⟨p11,m11,e11⟩ := one (a := col) (b := plus) (c := minus)
    odd del y zero (by decide) (Scale N (2)) (Scale N (1))
    (scaleInj odd _ (by decide)) (scaleInj odd _ (by decide)) (by
      intro p
      simp only [Scale,castTo,atLine,wrap,coord,ZMod.intCast_mod,Int.cast_add,Int.cast_sub,Int.cast_one,Int.cast_ofNat]
      ring)
  refine ⟨![p0,p1,p2,p3,p4,p5,p6,p7,p8,p9,p10,p11], ?_, ?_⟩
  · simp only [Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero,
      Finset.univ_eq_empty, Finset.sum_empty,add_zero,
      m0,m1,m2,m3,m4,m5,m6,m7,m8,m9,m10,m11,mass4]
    ring
  · simp only [Fin.sum_univ_succ,Matrix.cons_val_succ,Matrix.cons_val_zero,
      Finset.univ_eq_empty, Finset.sum_empty,add_zero,charges]
    linarith only [e0,e1,e2,e3,e4,e5,e6,e7,e8,e9,e10,e11]

#print axioms bundle

end
end Queens.Links168
