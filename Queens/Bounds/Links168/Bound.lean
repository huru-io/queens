import Queens.Bounds.Links168.Twelve
import Queens.Bounds.Links168.Payment

namespace Queens.Links168
open Finset Torus21 Torus21.Kind Audit168 Endpoint168
noncomputable section

variable {N n k h : ℕ} {R : Keep} {a b c : Kind}

/-- Real coercivity on the four line functions of the padded board.
All deleted-label, sixfold mass and energy hypotheses of Endpoint168.margin are
discharged here. -/
theorem bound (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R)
    (rough : 20 < (n+h).minFac) (rate : 9*k ≤ n) (pad : 5000000*h ≤ n)
    (y : Vec) (zero : ZeroOut R y) :
    59 * (n:ℝ) * mass4 (n+h) y ≤ 16000000 * form (n+h) R y := by
  have o : Odd ((↑(n+h : ℕ)):ℤ) := by simpa using odd
  have : NeZero (n+h) := ⟨by obtain ⟨t,ht⟩ := odd; omega⟩
  obtain ⟨P,hm,he⟩ := bundle o (fun a => (deleted bal a).1) y zero
  have mass : 0 ≤ mass4 (n+h) y := by
    have nn (a : Kind) : 0 ≤ norm2 (n+h) y a := sum_nonneg fun _ _ => sq_nonneg _
    exact add_nonneg (add_nonneg (add_nonneg (nn row) (nn col)) (nn plus)) (nn minus)
  exact Endpoint168.margin P rough n h rfl rate pad _ _ mass hm
    ((add_le_add le_rfl he).trans (payment odd bal y zero))

#print axioms bound

end
end Queens.Links168
