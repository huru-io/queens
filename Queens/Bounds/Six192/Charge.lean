import Queens.Bounds.Off189.Single

namespace Queens.Six192
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def Half (t x : G) := 0 < (t*x).val ∧ 2*(t*x).val < N

theorem budget (S : Finset G) (dense : 560684*N ≤ 5000001*#S) (t : G)
    (C : Finset G) (small : ∀ x ∈ C, Half t x) :
    ∑ x ∈ C, (nu S x)^2 ≤ 7917681/2000000 := by
  let D := C.image (fun x => -x)
  have pos : 0 < #S := by have := NeZero.pos N; omega
  have nz : 0 ∉ C := fun h => by simpa [Half] using small 0 h
  have sub : C ∪ D ⊆ univ.erase (0:G) := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    subst x
    rcases mem_union.mp hx with a|b
    · exact nz a
    · obtain ⟨z,hz,eq⟩ := mem_image.mp b
      exact nz ((neg_eq_zero.mp eq) ▸ hz)
  have dis : Disjoint C D := by
    rw [disjoint_left]
    intro x hx hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    obtain ⟨a,b⟩ := small y hy
    obtain ⟨c,d⟩ := small (-y) hx
    have f := ZMod.val_add_of_lt (a:=t*y) (b:=t*(-y)) (by omega)
    rw [mul_neg,add_neg_cancel,ZMod.val_zero] at f
    omega
  have h := sum_le_sum_of_subset_of_nonneg (f:=fun x => (nu S x)^2) sub (fun _ _ _ => sq_nonneg _)
  rw [sum_union dis,mass S pos] at h
  have e : ∑ x ∈ D, (nu S x)^2 = ∑ x ∈ C, (nu S x)^2 := by
    unfold D
    rw [sum_image (fun i _ j _ g => neg_inj.mp g)]
    simp only [nu,Mask173.reflect,Complex.norm_conj]
  rw [e] at h
  have d : 560684*(N:ℝ) ≤ 5000001*#S := by exact_mod_cast dense
  have z : (N:ℝ)/#S ≤ 5000001/560684 := by
    rw [div_le_iff₀ (by positivity)]
    linarith
  linarith

theorem charge (S : Finset G) (dense : 560684*N ≤ 5000001*#S) (M : G)
    (B : Finset G) (size : #B = 5) (x : 682/1000 ≤ nu S M)
    (y : 4786/1000 ≤ nu S M + ∑ a ∈ B, nu S a)
    (b1 : (nu S M)^2 + (∑ a ∈ B, (nu S a)^2) +
        (∑ a ∈ B, (nu S (M+a))^2) ≤ 7917681/2000000)
    (b2 : (nu S M)^2 + (∑ a ∈ B, (nu S (M-a))^2) +
        (∑ a ∈ B, (nu S (M+a))^2) ≤ 7917681/2000000) : False := by
  have pos : 0 < #S := by have := NeZero.pos N; omega
  have h := sum_le_sum (s:=B) (fun a _ => Off189.strip S pos M a)
  rw [← mul_sum,sum_sub_distrib,sum_add_distrib,sum_add_distrib,sum_const,sum_const,size] at h
  have tan (f : G → ℝ) (r : ℝ) :
      2*r*(∑ a ∈ B, f a) - 5*r^2 ≤ ∑ a ∈ B, (f a)^2 := by
    have l := sum_le_sum (s:=B) (fun a _ => show 2*r*f a - r^2 ≤ (f a)^2 by
      nlinarith only [sq_nonneg (f a-r)])
    rw [sum_sub_distrib,← mul_sum,sum_const,size] at l
    simpa using l
  norm_num at h
  linarith only [x,y,b1,b2,h,sq_nonneg (nu S M-682/1000),
    tan (nu S) (8208/10000), tan (fun a => nu S (M-a)) (8208/10000),
    tan (fun a => nu S (M+a)) (1848/10000)]

#print axioms charge
end
end Queens.Six192
