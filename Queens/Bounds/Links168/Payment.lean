import Queens.Bounds.Links168.Charges

namespace Queens.Links168
open Finset Torus21 Torus21.Kind Audit168 Endpoint168
noncomputable section

variable {N n k h : ℕ} {R : Keep} {a b c : Kind}

def atVal (N : ℕ) (y : Vec) (i : Kind) (p : Point) := y i (atLine N i p)
def fullSq (N : ℕ) (y : Vec) (p : Point) :=
  (atVal N y row p + atVal N y col p + atVal N y plus p + atVal N y minus p)^2

def omitted (N : ℕ) (R : Keep) (y : Vec) (i : Kind) :=
  ∑ p ∈ grid N, if atLine N i p ∈ R i then 0 else fullSq N y p

def tax (N : ℕ) (R : Keep) (y : Vec) (a c : Kind) :=
  ∑ p ∈ grid N, if atLine N c p ∈ R c then 0 else (atVal N y a p)^2

theorem tax_total (odd : Odd (N:ℤ)) (ne : a ≠ c) (y : Vec) (R : Keep) :
    tax N R y a c = (#(axis N \ R c):ℝ) * norm2 N y a := by
  unfold tax atVal
  rw [split_grid odd ne (fun u v => if v ∈ R c then 0 else (y a u)^2)]
  unfold norm2
  rw [mul_sum]
  apply sum_congr rfl
  intro u _
  have e : (axis N).filter (fun v => v ∉ R c) = axis N \ R c := by ext; simp
  rw [show (∑ v ∈ axis N, if v ∈ R c then (0:ℝ) else (y a u)^2) =
        ∑ v ∈ (axis N).filter (fun v => v ∉ R c), (y a u)^2 by
          rw [sum_filter]; simp, e,sum_const,nsmul_eq_mul]

theorem three (N : ℕ) (R : Keep) (y : Vec) (zero : ZeroOut R y) (a b c t : Kind)
    (e : ∀ p, atVal N y a p + atVal N y b p + atVal N y c p + atVal N y t p =
      atVal N y row p + atVal N y col p + atVal N y plus p + atVal N y minus p) :
    omitted N R y t + loss N R y a b t + loss N R y a c t + loss N R y b c t =
      3 * (tax N R y a t + tax N R y b t + tax N R y c t) := by
  unfold omitted loss tax
  simp only [← sum_add_distrib, mul_sum]
  apply sum_congr rfl
  intro p _
  unfold edge fullSq
  rw [← e p]
  by_cases mem : atLine N t p ∈ R t
  · simp [mem]
  · simp only [atVal,ite_eq_right mem,zero _ _ mem]
    ring

theorem losses_cover (N : ℕ) (R : Keep) (y : Vec) :
    (∑ p ∈ grid N, fullSq N y p) ≤ (∑ p ∈ cells N R, fullSq N y p) +
      omitted N R y row + omitted N R y col + omitted N R y plus + omitted N R y minus := by
  unfold cells omitted
  rw [sum_filter]
  simp only [← sum_add_distrib]
  apply sum_le_sum
  intro p _
  have nn : 0 ≤ fullSq N y p := sq_nonneg _
  split_ifs <;> first | linarith only [nn] | tauto

theorem cross (odd : Odd (N:ℤ)) (ne : a ≠ b) (y : Vec) :
    (∑ p ∈ grid N, atVal N y a p * atVal N y b p) = total N y a * total N y b := by
  unfold atVal total
  rw [split_grid odd ne (fun u v => y a u * y b v),sum_mul]
  simp only [mul_sum]

theorem squares (odd : Odd (N:ℤ)) (ne : a ≠ b) (y : Vec) :
    (∑ p ∈ grid N, (atVal N y a p)^2) = (N:ℝ) * norm2 N y a := by
  unfold atVal norm2
  have e := split_grid odd ne (fun u _ => (y a u)^2)
  simpa [card_axis,← mul_sum] using e

set_option maxHeartbeats 4000000 in
theorem expand (odd : Odd (N:ℤ)) (y : Vec) :
    (∑ p ∈ grid N, fullSq N y p) = (N:ℝ) * mass4 N y + 2 * (total N y row * total N y col +
       total N y row * total N y plus +
       total N y row * total N y minus +
       total N y col * total N y plus +
       total N y col * total N y minus +
       total N y plus * total N y minus) := by
  have e (p : Point) : fullSq N y p =
      (atVal N y row p)^2 + (atVal N y col p)^2 + (atVal N y plus p)^2 + (atVal N y minus p)^2 + 2 * (atVal N y row p * atVal N y col p +
       atVal N y row p * atVal N y plus p +
       atVal N y row p * atVal N y minus p +
       atVal N y col p * atVal N y plus p +
       atVal N y col p * atVal N y minus p +
       atVal N y plus p * atVal N y minus p) := by
    unfold fullSq
    ring
  simp only [e,sum_add_distrib, ← mul_sum]
  rw [squares odd (a:=row) (b:=col) (by decide),
      squares odd (a:=col) (b:=row) (by decide),
      squares odd (a:=plus) (b:=row) (by decide),
      squares odd (a:=minus) (b:=row) (by decide),
      cross odd (a:=row) (b:=col) (by decide),
      cross odd (a:=row) (b:=plus) (by decide),
      cross odd (a:=row) (b:=minus) (by decide),
      cross odd (a:=col) (b:=plus) (by decide),
      cross odd (a:=col) (b:=minus) (by decide),
      cross odd (a:=plus) (b:=minus) (by decide)]
  unfold mass4
  ring

set_option maxHeartbeats 4000000 in
theorem payment (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R)
    (y : Vec) (zero : ZeroOut R y) :
    (((n+h:ℕ):ℝ) - 9*k - 6*h)*mass4 (n+h) y + charges (n+h) R y ≤ form (n+h) R y := by
  have ho : Odd ((n+h:ℕ):ℤ) := by exact_mod_cast odd
  have cov := losses_cover (n+h) R y
  rw [expand ho] at cov
  have nn (a : Kind) : 0 ≤ norm2 (n+h) y a := sum_nonneg fun _ _ => sq_nonneg _
  have t0 := three (n+h) R y zero col plus minus row (fun p => by ring)
  rw [tax_total ho (a:=col) (c:=row) (by decide),
      tax_total ho (a:=plus) (c:=row) (by decide),
      tax_total ho (a:=minus) (c:=row) (by decide)] at t0
  have d0 : (#(axis (n+h) \ R row):ℝ) ≤ ((k:ℝ) + h) := by
    have e := (deleted bal row).2
    simp at e
    exact_mod_cast e
  have t1 := three (n+h) R y zero row plus minus col (fun p => by ring)
  rw [tax_total ho (a:=row) (c:=col) (by decide),
      tax_total ho (a:=plus) (c:=col) (by decide),
      tax_total ho (a:=minus) (c:=col) (by decide)] at t1
  have d1 : (#(axis (n+h) \ R col):ℝ) ≤ ((k:ℝ) + h) := by
    have e := (deleted bal col).2
    simp at e
    exact_mod_cast e
  have t2 := three (n+h) R y zero row col minus plus (fun p => by ring)
  rw [tax_total ho (a:=row) (c:=plus) (by decide),
      tax_total ho (a:=col) (c:=plus) (by decide),
      tax_total ho (a:=minus) (c:=plus) (by decide)] at t2
  have d2 : (#(axis (n+h) \ R plus):ℝ) ≤ (k:ℝ) := by
    have e := (deleted bal plus).2
    simp at e
    exact_mod_cast e
  have t3 := three (n+h) R y zero row col plus minus (fun p => by ring)
  rw [tax_total ho (a:=row) (c:=minus) (by decide),
      tax_total ho (a:=col) (c:=minus) (by decide),
      tax_total ho (a:=plus) (c:=minus) (by decide)] at t3
  have d3 : (#(axis (n+h) \ R minus):ℝ) ≤ (k:ℝ) := by
    have e := (deleted bal minus).2
    simp at e
    exact_mod_cast e

  have tt : 3 * ((#(axis (n+h) \ R row):ℝ) * norm2 (n+h) y col +
      (#(axis (n+h) \ R row):ℝ) * norm2 (n+h) y plus +
      (#(axis (n+h) \ R row):ℝ) * norm2 (n+h) y minus +
      (#(axis (n+h) \ R col):ℝ) * norm2 (n+h) y row +
      (#(axis (n+h) \ R col):ℝ) * norm2 (n+h) y plus +
      (#(axis (n+h) \ R col):ℝ) * norm2 (n+h) y minus +
      (#(axis (n+h) \ R plus):ℝ) * norm2 (n+h) y row +
      (#(axis (n+h) \ R plus):ℝ) * norm2 (n+h) y col +
      (#(axis (n+h) \ R plus):ℝ) * norm2 (n+h) y minus +
      (#(axis (n+h) \ R minus):ℝ) * norm2 (n+h) y row +
      (#(axis (n+h) \ R minus):ℝ) * norm2 (n+h) y col +
      (#(axis (n+h) \ R minus):ℝ) * norm2 (n+h) y plus) ≤
      (9*(k:ℝ) + 6*h)*mass4 (n+h) y := by
    unfold mass4
    linarith only [mul_le_mul_of_nonneg_right d0 (nn col),
      mul_le_mul_of_nonneg_right d0 (nn plus),
      mul_le_mul_of_nonneg_right d0 (nn minus),
      mul_le_mul_of_nonneg_right d1 (nn row),
      mul_le_mul_of_nonneg_right d1 (nn plus),
      mul_le_mul_of_nonneg_right d1 (nn minus),
      mul_le_mul_of_nonneg_right d2 (nn row),
      mul_le_mul_of_nonneg_right d2 (nn col),
      mul_le_mul_of_nonneg_right d2 (nn minus),
      mul_le_mul_of_nonneg_right d3 (nn row),
      mul_le_mul_of_nonneg_right d3 (nn col),
      mul_le_mul_of_nonneg_right d3 (nn plus),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (nn row),
      mul_nonneg (Nat.cast_nonneg (α:=ℝ) h) (nn col)]
  unfold charges form
  change _ ≤ (∑ p ∈ cells (n+h) R, fullSq (n+h) y p) - _
  linarith only [t0,t1,t2,t3,tt,cov]

#print axioms payment
end
end Queens.Links168
