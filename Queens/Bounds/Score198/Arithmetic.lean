import Queens.Bounds.Score198.Positive
import Queens.Bounds.Score198.Negative
import Queens.Bounds.Score198.Middle
import Queens.Bounds.Score198.Transfer
import Queens.Bounds.Shape198.Five

namespace Queens.Score198
open Finset

theorem unpack {N : ℕ} {a b c d e : ℕ} (f : ℕ → ℝ)
    (len : #({a,b,c,d,e} : Finset ℕ) = 5)
    (lo : ∀ i ∈ ({a,b,c,d,e} : Finset ℕ), 0 < i ∧ 4*i < N)
    (high : 4104/1000 ≤ ∑ i ∈ ({a,b,c,d,e} : Finset ℕ), f i) :
    [a,b,c,d,e].Nodup ∧ (∀ i ∈ [a,b,c,d,e], 4*i < N) ∧
      4104/1000 ≤ f a + f b + f c + f d + f e := by
  have nd := nd5 len
  refine ⟨nd,?_,?_⟩
  · intro i hi
    exact (lo i (by simpa using hi)).2
  · have eq := list_sum f _ nd
    simp only [List.toFinset_cons,List.toFinset_nil,List.map_cons,List.map_nil,
      List.sum_cons,List.sum_nil,add_zero,insert_empty_eq] at eq
    linarith only [high,eq]

set_option maxHeartbeats 1200000 in
theorem arithmetic (N : ℕ) : Local N := by
  intro f A p ray len lo lock high
  rcases Shape198.classify_strong A len (fun i hi => (lo i hi).1) lock with h|h|h
  · obtain ⟨x,y,xp,yp,rfl⟩ := h
    obtain ⟨nd,small,big⟩ := unpack f len lo high
    by_cases half : 2*y = x
    · have inside := (lo y (by simp)).2
      have r := ray y yp (by omega)
      rw [show x = 2*y by omega,show 2*(2*y)=4*y by omega,show 2*y+y=3*y by omega,
        show 4*y+y=5*y by omega] at big
      linarith only [r,big]
    by_cases triple : y = 3*x
    · have inside := (lo x (by simp)).2
      have r := ray x xp (by omega)
      rw [triple,show x+3*x=4*x by omega,show 2*x+3*x=5*x by omega] at big
      linarith only [r,big]
    exact positive p x y xp yp half triple nd small big
  · obtain ⟨x,y,yp,yx,rfl⟩ := h
    obtain ⟨nd,small,big⟩ := unpack f len lo high
    exact negative p x y yp yx nd small big
  · obtain ⟨x,y,yp,yx,rfl⟩ := h
    obtain ⟨nd,small,big⟩ := unpack f len lo high
    exact middle p x y yp yx nd small big

#print axioms unpack
#print axioms arithmetic
end Queens.Score198
