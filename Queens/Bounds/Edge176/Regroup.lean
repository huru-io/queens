import Queens.Bounds.Edge176.Fourier

namespace Queens.Edge176
open Finset Links168 Audit168 Torus21 Torus21.Kind
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def cut (δ : ℝ) (D : Keep) (c : Kind) (k : G) := min (1-mu N D c k) δ

def payment (δ : ℝ) (D : Keep) (h : G) (a : Kind) (k : G) : ℝ :=
  match a with
  | row => 2*cut δ D col k + cut δ D plus k + cut δ D plus (h*k) +
      cut δ D minus k + cut δ D minus (h*k)
  | col => 2*cut δ D row k + cut δ D plus k + cut δ D plus (h*k) +
      cut δ D minus k + cut δ D minus (h*k)
  | plus => 2*cut δ D minus k + cut δ D row k + cut δ D row (2*k) +
      cut δ D col k + cut δ D col (2*k)
  | minus => 2*cut δ D plus k + cut δ D row k + cut δ D row (2*k) +
      cut δ D col k + cut δ D col (2*k)

def account (δ : ℝ) (D : Keep) (h : G) (y : Vec) (a : Kind) :=
  ∑ k ∈ univ.erase (0:G),
    (payment δ D h a k * (X N y a k)^2 + ((1-δ)/2)*(X N y a k-X N y a (2*k))^2)

/-- Each mixed pair pays a quarter of both squared gradients plus a telescoping difference. -/
theorem pair (δ u v w x x' y y' : ℝ) (hi : δ ≤ 1) :
    (min (1-u) δ + min (1-w) δ)*x^2 + (min (1-u) δ + min (1-v) δ)*y^2 +
      ((1-δ)/4)*((x-x')^2+(y-y')^2) +
      (min (1-v) δ*x'^2 - (1-δ)/2*(x'-y')^2) -
      (min (1-w) δ*x^2 - (1-δ)/2*(x-y)^2) ≤
        term δ u x y + term δ v x' y := by
  unfold term
  have h := mul_nonneg (sub_nonneg.mpr hi)
    (add_nonneg (sq_nonneg (x+x'-2*y)) (sq_nonneg (y+y'-2*x')))
  linarith only [h]

theorem permute (h : G) (inv : 2*h=1) (f : G → ℝ) :
    (∑ k ∈ univ.erase (0:G), f (2*k)) = ∑ k ∈ univ.erase (0:G), f k := by
  have hl (x : G) : h*(2*x)=x := by rw [← mul_assoc,mul_comm h,inv,one_mul]
  have hr (x : G) : 2*(h*x)=x := by rw [← mul_assoc,inv,one_mul]
  let e : G ≃ G := ⟨fun x => 2*x,fun x => h*x,hl,hr⟩
  have t : (∑ k : G, f (2*k)) = ∑ k : G, f k := Equiv.sum_comp e f
  rw [← sum_erase_add _ _ (mem_univ (0:G)), ← sum_erase_add _ f (mem_univ (0:G)),mul_zero] at t
  exact add_right_cancel t

def mixedBill (δ : ℝ) (D : Keep) (h : G) (y : Vec) (a b c d : Kind) :=
  ∑ k ∈ univ.erase (0:G),
    ((cut δ D c k + cut δ D d (h*k))*(X N y a k)^2 +
     (cut δ D c k + cut δ D d k)*(X N y b k)^2 +
     ((1-δ)/4)*((X N y a k-X N y a (2*k))^2+(X N y b k-X N y b (2*k))^2))

theorem mixed (δ : ℝ) (hi : δ ≤ 1) (D : Keep) (h : G) (inv : 2*h=1) (y : Vec)
    (a b c d : Kind) :
    mixedBill δ D h y a b c d ≤ flux δ N D y a b c 1 1 + flux δ N D y a b d 2 1 := by
  let f (k : G) := cut δ D d (h*k)*(X N y a k)^2 - (1-δ)/2*(X N y a k-X N y b k)^2
  have p : mixedBill δ D h y a b c d + (∑ k ∈ univ.erase (0:G), f (2*k)) -
      (∑ k ∈ univ.erase (0:G), f k) ≤ flux δ N D y a b c 1 1 + flux δ N D y a b d 2 1 := by
    unfold mixedBill flux
    rw [← sum_add_distrib,← sum_sub_distrib,← sum_add_distrib]
    apply sum_le_sum
    intro k _
    have hk : h*(2*k)=k := by rw [← mul_assoc,mul_comm h,inv,one_mul]
    simp only [f,hk,Int.cast_one,one_mul,Int.cast_ofNat,cut]
    exact pair _ _ _ _ _ _ _ _ hi
  rw [permute h inv f,add_sub_cancel_right] at p
  exact p

#print axioms pair
#print axioms permute
#print axioms mixed
end
end Queens.Edge176
