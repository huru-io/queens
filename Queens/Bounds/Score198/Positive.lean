import Queens.Bounds.Score198.Core
namespace Queens.Score198
open Finset

set_option maxHeartbeats 9000000
set_option maxRecDepth 8192
variable {N : ℕ} {f : ℕ → ℝ}

theorem positive_0 (p : Profile N f) (x y : ℕ) (xp : 0 < x) (yp : 0 < y) (_half : 2*y ≠ x) (_triple : y ≠ 3*x)
    (_nd : [x,2*x,y,x+y,2*x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,x+y,2*x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (x+y) + f (2*x+y))
    (special : 2*y = 3*x) : False := by
  have hi := necessary p (2*x) (2*x+y) (x) (y) (x+y) (by linarith only [high])
  simp at _nd lo
  have distinct : [2*x,2*x+y,x,y,x+y,gap (2*x) (y),(x)+(2*x+y),(2*x+y)+(x+y)].Nodup := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have size : ∀ z ∈ ([2*x,2*x+y,x,y,x+y,gap (2*x) (y),(x)+(2*x+y),(2*x+y)+(x+y)] : List ℕ), 0 < z ∧ 2*z < N := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have h := list_mass p _ distinct size
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  unfold score at hi
  rw [show ((2*x)+(y) : ℕ) = 2*x+y by (try unfold gap); omega] at hi
  rw [show ((y)+(x) : ℕ) = x+y by (try unfold gap); omega] at hi
  rw [show (gap (y) (x) : ℕ) = gap (2*x) (y) by (try unfold gap); omega] at hi
  rw [show (gap (x) (2*x+y) : ℕ) = x+y by (try unfold gap); omega] at hi
  rw [show (gap (2*x+y) (x+y) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show ((x+y)+(2*x) : ℕ) = (x)+(2*x+y) by (try unfold gap); omega] at hi
  rw [show (gap (x+y) (2*x) : ℕ) = gap (2*x) (y) by (try unfold gap); omega] at hi
  linarith only [h,hi,
    sq_nonneg (f (2*x) - 477/1000),
    sq_nonneg (f (2*x+y) - 954/1000),
    sq_nonneg (f (x) - 954/1000),
    sq_nonneg (f (y) - 795/1000),
    sq_nonneg (f (x+y) - 795/1000),
    sq_nonneg (f (gap (2*x) (y)) - 636/1000),
    sq_nonneg (f ((x)+(2*x+y)) - 477/1000),
    sq_nonneg (f ((2*x+y)+(x+y)) - 159/1000)]

theorem positive_1 (p : Profile N f) (x y : ℕ) (xp : 0 < x) (yp : 0 < y) (_half : 2*y ≠ x) (_triple : y ≠ 3*x)
    (_nd : [x,2*x,y,x+y,2*x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,x+y,2*x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (x+y) + f (2*x+y))
    (special : 1*y = 4*x) : False := by
  have hi := necessary p (2*x) (2*x+y) (x) (y) (x+y) (by linarith only [high])
  simp at _nd lo
  have distinct : [2*x,2*x+y,x,y,x+y,gap (y) (x),(x)+(2*x+y),(2*x+y)+(x+y)].Nodup := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have size : ∀ z ∈ ([2*x,2*x+y,x,y,x+y,gap (y) (x),(x)+(2*x+y),(2*x+y)+(x+y)] : List ℕ), 0 < z ∧ 2*z < N := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have h := list_mass p _ distinct size
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  unfold score at hi
  rw [show ((2*x)+(y) : ℕ) = 2*x+y by (try unfold gap); omega] at hi
  rw [show (gap (2*x) (y) : ℕ) = 2*x by (try unfold gap); omega] at hi
  rw [show ((y)+(x) : ℕ) = x+y by (try unfold gap); omega] at hi
  rw [show (gap (x) (2*x+y) : ℕ) = x+y by (try unfold gap); omega] at hi
  rw [show (gap (2*x+y) (x+y) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show ((x+y)+(2*x) : ℕ) = (x)+(2*x+y) by (try unfold gap); omega] at hi
  rw [show (gap (x+y) (2*x) : ℕ) = gap (y) (x) by (try unfold gap); omega] at hi
  linarith only [h,hi,
    sq_nonneg (f (2*x) - 636/1000),
    sq_nonneg (f (2*x+y) - 954/1000),
    sq_nonneg (f (x) - 954/1000),
    sq_nonneg (f (y) - 795/1000),
    sq_nonneg (f (x+y) - 795/1000),
    sq_nonneg (f (gap (y) (x)) - 477/1000),
    sq_nonneg (f ((x)+(2*x+y)) - 477/1000),
    sq_nonneg (f ((2*x+y)+(x+y)) - 159/1000)]

theorem positive_2 (p : Profile N f) (x y : ℕ) (xp : 0 < x) (yp : 0 < y) (half : 2*y ≠ x) (triple : y ≠ 3*x)
    (nd : [x,2*x,y,x+y,2*x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,x+y,2*x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (x+y) + f (2*x+y))
    (n0 : ¬ 2*y = 3*x) (n1 : ¬ 1*y = 4*x) : False := by
  have hi := necessary p (2*x) (2*x+y) (x) (y) (x+y) (by linarith only [high])
  simp at nd lo
  have distinct : [2*x,2*x+y,x,y,x+y,gap (2*x) (y),gap (y) (x),(x)+(2*x+y),(2*x+y)+(x+y)].Nodup := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have size : ∀ z ∈ ([2*x,2*x+y,x,y,x+y,gap (2*x) (y),gap (y) (x),(x)+(2*x+y),(2*x+y)+(x+y)] : List ℕ), 0 < z ∧ 2*z < N := by
    simp [gap]; (repeat' apply And.intro) <;> omega
  have h := list_mass p _ distinct size
  simp only [List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,add_zero] at h
  unfold score at hi
  rw [show ((2*x)+(y) : ℕ) = 2*x+y by omega] at hi
  rw [show ((y)+(x) : ℕ) = x+y by omega] at hi
  rw [show (gap (x) (2*x+y) : ℕ) = x+y by (try unfold gap); omega] at hi
  rw [show (gap (2*x+y) (x+y) : ℕ) = x by (try unfold gap); omega] at hi
  rw [show ((x+y)+(2*x) : ℕ) = (x)+(2*x+y) by omega] at hi
  rw [show (gap (x+y) (2*x) : ℕ) = gap (y) (x) by (try unfold gap); omega] at hi
  linarith only [h,hi,
    sq_nonneg (f (2*x) - 477/1000),
    sq_nonneg (f (2*x+y) - 954/1000),
    sq_nonneg (f (x) - 954/1000),
    sq_nonneg (f (y) - 795/1000),
    sq_nonneg (f (x+y) - 795/1000),
    sq_nonneg (f (gap (2*x) (y)) - 159/1000),
    sq_nonneg (f (gap (y) (x)) - 477/1000),
    sq_nonneg (f ((x)+(2*x+y)) - 477/1000),
    sq_nonneg (f ((2*x+y)+(x+y)) - 159/1000)]

theorem positive (p : Profile N f) (x y : ℕ) (xp : 0 < x) (yp : 0 < y) (half : 2*y ≠ x) (triple : y ≠ 3*x)
    (nd : [x,2*x,y,x+y,2*x+y].Nodup)
    (lo : ∀ z ∈ ([x,2*x,y,x+y,2*x+y] : List ℕ), 4*z < N)
    (high : 4104/1000 ≤ f (x) + f (2*x) + f (y) + f (x+y) + f (2*x+y)) : False := by
  by_cases h0 : 2*y = 3*x
  · exact positive_0 p x y xp yp half triple nd lo high h0
  by_cases h1 : 1*y = 4*x
  · exact positive_1 p x y xp yp half triple nd lo high h1
  exact positive_2 p x y xp yp half triple nd lo high h0 h1

#print axioms positive
end Queens.Score198
