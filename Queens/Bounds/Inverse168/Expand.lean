import Queens.Bounds.Inverse168.Response
import Queens.Bounds.Links168.Definition

/-! The two presentations of the quadratic form use different domains.
Extend a function on the retained labels by zero on each deleted line. -/
namespace Queens.Inverse168
open Finset Torus21 Torus21.Kind Audit168
open Links168 (Vec ZeroOut mass4 norm2)
noncomputable section

variable {n k h N : ℕ} {R : Keep} {a : Kind} {p : Point}

/-- Classwise sums of an arbitrary function on the four disjoint label sets. -/
theorem one_class (f : Label → ℝ) (R : Keep) (a : Kind) :
    (∑ u ∈ R a, f (a,u)) = ∑ i ∈ labels R, if i.1 = a then f i else 0 := by
  have e : (labels R).filter (fun i => i.1 = a) = (R a).image (Prod.mk a) := by
    ext ⟨b,u⟩
    simp only [mem_filter,mem_labels,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨h,rfl⟩; exact ⟨u,h,rfl,rfl⟩
    · rintro ⟨v,h,rfl,rfl⟩; exact ⟨h,rfl⟩
  rw [← sum_filter,e,sum_image]
  exact fun _ _ _ _ eq => congrArg Prod.snd eq

theorem class_sum (R : Keep) (f : Label → ℝ) :
    (∑ i ∈ labels R, f i) = (∑ u ∈ R row, f (row,u)) + (∑ u ∈ R col, f (col,u)) +
    (∑ u ∈ R plus, f (plus,u)) + (∑ u ∈ R minus, f (minus,u)) := by
  rw [one_class f R row,one_class f R col,one_class f R plus,one_class f R minus,
    ← sum_add_distrib,← sum_add_distrib,← sum_add_distrib]
  apply sum_congr rfl
  rintro ⟨a,z⟩ _
  cases a <;> simp

def expand (R : Keep) (x : Label → ℝ) : Vec :=
  fun a u => if u ∈ R a then x (a,u) else 0

theorem zero_out (R : Keep) (x : Label → ℝ) : ZeroOut R (expand R x) := by
  intro a u miss
  simp [expand,miss]

theorem total_class (bal : Balanced n k h R) (x : Label → ℝ) (a : Kind) :
    Links168.total (n+h) (expand R x) a = ∑ u ∈ R a, x (a,u) := by
  unfold Links168.total
  rw [← sum_subset (bal.sub a) (f := expand R x a) (fun u _ m => zero_out R x a u m)]
  exact sum_congr rfl fun u m => by simp [expand,m]

theorem norm_class (bal : Balanced n k h R) (x : Label → ℝ) (a : Kind) :
    norm2 (n+h) (expand R x) a = ∑ u ∈ R a, (x (a,u))^2 := by
  unfold norm2
  rw [← sum_subset (bal.sub a) (f := fun u => (expand R x a u)^2)
    (fun u _ m => by rw [zero_out R x a u m]; norm_num)]
  exact sum_congr rfl fun u m => by simp [expand,m]

theorem norm_expand (bal : Balanced n k h R) (x : Label → ℝ) :
    mass4 (n+h) (expand R x) = ∑ i ∈ labels R, (x i)^2 := by
  unfold mass4
  rw [class_sum R (fun i => (x i)^2)]
  simp only [norm_class bal]

theorem between (R : Keep) (x : Label → ℝ) (a : Kind) :
    (∑ j ∈ labels R, (cross Prod.fst a j:ℝ) * x j) =
    (∑ j ∈ labels R, x j) - ∑ u ∈ R a, x (a,u) := by
  rw [one_class x R a,← sum_sub_distrib]
  apply sum_congr rfl
  intro j _
  by_cases e : j.1 = a <;> simp [cross,mark,e]

theorem cross_expand (bal : Balanced n k h R) (x : Label → ℝ) :
    let t := Links168.total (n+h) (expand R x)
    (∑ i ∈ labels R, x i * ∑ j ∈ labels R, (cross Prod.fst i.1 j:ℝ) * x j) =
      2 * (t row * t col + t row * t plus + t row * t minus +
        t col * t plus + t col * t minus + t plus * t minus) := by
  let t := Links168.total (n+h) (expand R x)
  let s := ∑ i ∈ labels R, x i
  have total : s = t row + t col + t plus + t minus := by
    unfold s t
    rw [class_sum R x]
    simp only [total_class bal]
  have one (a : Kind) :
      (∑ u ∈ R a, x (a,u) * ∑ j ∈ labels R, (cross Prod.fst a j:ℝ) * x j) = t a * (s - t a) := by
    rw [← sum_mul,between,← total_class bal x a]
  change _ = 2 * (t row * t col + t row * t plus + t row * t minus +
        t col * t plus + t col * t minus + t plus * t minus)
  rw [class_sum R (fun i => x i * ∑ j ∈ labels R, (cross Prod.fst i.1 j:ℝ) * x j)]
  simp only [one]
  rw [total]
  ring

#print axioms norm_expand
#print axioms cross_expand
end
end Queens.Inverse168
