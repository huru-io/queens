import Queens.Bounds.Score198.Core
namespace Queens.Score198
open Finset

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
variable {N : ℕ} {f : ℕ → ℝ}

theorem middle_0 (p : Profile N f) (x y : ℕ) (yx : 0 < y) (xy : y < x)
    (_nd : [x,2*x,y,2*x-y,x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,2*x-y,x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (2*x-y) + f (x+y))
    (special : 3*y = 1*x) : False := by
  have hi := necessary p (x) (x+y) (y) (2*x) (2*x-y) (by linarith only [high])
  simp at _nd lo
  have distinct : [x,x+y,y,2*x,2*x-y,(x)+(2*x),(2*x)+(y),(2*x-y)+(x),gap (2*x-y) (x)].Nodup := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have size : ∀ z ∈ ([x,x+y,y,2*x,2*x-y,(x)+(2*x),(2*x)+(y),(2*x-y)+(x),gap (2*x-y) (x)] : List ℕ), 0 < z ∧ 2*z < N := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have h := list_mass p _ distinct size
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  unfold score at hi
  rw [show (gap (x) (2*x) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show (gap (2*x) (y) : ℕ) = 2*x-y by (try unfold gap); omega] at hi
  rw [show ((y)+(x+y) : ℕ) = 2*x-y by (try unfold gap); omega] at hi
  rw [show (gap (y) (x+y) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show ((x+y)+(2*x-y) : ℕ) = (x)+(2*x) by (try unfold gap); omega] at hi
  rw [show (gap (x+y) (2*x-y) : ℕ) = y by (try unfold gap); omega] at hi
  linarith only [h,hi,
    sq_nonneg (f (x) - 795/1000),
    sq_nonneg (f (x+y) - 795/1000),
    sq_nonneg (f (y) - 954/1000),
    sq_nonneg (f (2*x) - 795/1000),
    sq_nonneg (f (2*x-y) - 795/1000),
    sq_nonneg (f ((x)+(2*x)) - 318/1000),
    sq_nonneg (f ((2*x)+(y)) - 159/1000),
    sq_nonneg (f ((2*x-y)+(x)) - 318/1000),
    sq_nonneg (f (gap (2*x-y) (x)) - 318/1000)]

theorem middle_1 (p : Profile N f) (x y : ℕ) (yx : 0 < y) (xy : y < x)
    (_nd : [x,2*x,y,2*x-y,x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,2*x-y,x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (2*x-y) + f (x+y))
    (special : 3*y = 2*x) : False := by
  have hi := necessary p (x) (x+y) (y) (2*x) (2*x-y) (by linarith only [high])
  simp at _nd lo
  have distinct : [x,x+y,y,2*x,2*x-y,(x)+(2*x),(2*x)+(y),(y)+(x+y),gap (x+y) (2*x-y)].Nodup := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have size : ∀ z ∈ ([x,x+y,y,2*x,2*x-y,(x)+(2*x),(2*x)+(y),(y)+(x+y),gap (x+y) (2*x-y)] : List ℕ), 0 < z ∧ 2*z < N := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have h := list_mass p _ distinct size
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  unfold score at hi
  rw [show (gap (x) (2*x) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show (gap (2*x) (y) : ℕ) = 2*x-y by (try unfold gap); omega] at hi
  rw [show (gap (y) (x+y) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show ((x+y)+(2*x-y) : ℕ) = (x)+(2*x) by (try unfold gap); omega] at hi
  rw [show ((2*x-y)+(x) : ℕ) = (y)+(x+y) by (try unfold gap); omega] at hi
  rw [show (gap (2*x-y) (x) : ℕ) = gap (x+y) (2*x-y) by (try unfold gap); omega] at hi
  linarith only [h,hi,
    sq_nonneg (f (x) - 795/1000),
    sq_nonneg (f (x+y) - 795/1000),
    sq_nonneg (f (y) - 795/1000),
    sq_nonneg (f (2*x) - 795/1000),
    sq_nonneg (f (2*x-y) - 636/1000),
    sq_nonneg (f ((x)+(2*x)) - 318/1000),
    sq_nonneg (f ((2*x)+(y)) - 159/1000),
    sq_nonneg (f ((y)+(x+y)) - 477/1000),
    sq_nonneg (f (gap (x+y) (2*x-y)) - 477/1000)]

theorem middle_2 (p : Profile N f) (x y : ℕ) (yx : 0 < y) (xy : y < x)
    (nd : [x,2*x,y,2*x-y,x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,2*x-y,x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (2*x-y) + f (x+y))
    (n0 : ¬ 3*y = 1*x) (n1 : ¬ 3*y = 2*x) : False := by
  have hi := necessary p (x) (x+y) (y) (2*x) (2*x-y) (by linarith only [high])
  simp at nd lo
  have distinct : [x,x+y,y,2*x,2*x-y,(x)+(2*x),(2*x)+(y),(y)+(x+y),gap (x+y) (2*x-y),(2*x-y)+(x),gap (2*x-y) (x)].Nodup := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have size : ∀ z ∈ ([x,x+y,y,2*x,2*x-y,(x)+(2*x),(2*x)+(y),(y)+(x+y),gap (x+y) (2*x-y),(2*x-y)+(x),gap (2*x-y) (x)] : List ℕ), 0 < z ∧ 2*z < N := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have h := list_mass p _ distinct size
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  unfold score at hi
  rw [show (gap (x) (2*x) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show (gap (2*x) (y) : ℕ) = 2*x-y by (try unfold gap); omega] at hi
  rw [show (gap (y) (x+y) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show ((x+y)+(2*x-y) : ℕ) = (x)+(2*x) by omega] at hi
  linarith only [h,hi,
    sq_nonneg (f (x) - 795/1000),
    sq_nonneg (f (x+y) - 795/1000),
    sq_nonneg (f (y) - 795/1000),
    sq_nonneg (f (2*x) - 795/1000),
    sq_nonneg (f (2*x-y) - 636/1000),
    sq_nonneg (f ((x)+(2*x)) - 318/1000),
    sq_nonneg (f ((2*x)+(y)) - 159/1000),
    sq_nonneg (f ((y)+(x+y)) - 159/1000),
    sq_nonneg (f (gap (x+y) (2*x-y)) - 159/1000),
    sq_nonneg (f ((2*x-y)+(x)) - 318/1000),
    sq_nonneg (f (gap (2*x-y) (x)) - 318/1000)]

theorem middle (p : Profile N f) (x y : ℕ) (yx : 0 < y) (xy : y < x)
    (nd : [x,2*x,y,2*x-y,x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,2*x-y,x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (2*x-y) + f (x+y)) : False := by
  by_cases h0 : 3*y = 1*x
  · exact middle_0 p x y yx xy nd lo high h0
  by_cases h1 : 3*y = 2*x
  · exact middle_1 p x y yx xy nd lo high h1
  exact middle_2 p x y yx xy nd lo high h0 h1

#print axioms middle
end Queens.Score198
