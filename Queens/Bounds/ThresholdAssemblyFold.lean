import Queens.Bounds.ThresholdAssemblySums

namespace Queens.ThresholdAssembly
open ThresholdProduct

def edge (t h i : Int) := mag (2*i - (t-1)) - h
def axis (N t h i : Int) := if i < N then edge t h (min i (N-1-i)) else h

def bill (N t h : Int) (f : Board) (i : Int) :=
  axis N t h i + axis N t h (f i) + tent h (i-f i) + tent h (i+f i-(N-1))

theorem edge_sum (t : Nat) (h : Int) :
    2 * total t (edge t h) = (t:Int)*t - (t:Int)%2 - 2*h*t := by
  let a := t / 2
  let b := t - a
  have eq : a+b = t := by unfold b a; omega
  have l := sum_line a (edge t h) (-2) ((t:Int)-1-h) (by
    intro i hi
    obtain ⟨lo,up⟩ := mem_indices.mp hi
    unfold edge mag
    unfold a at up
    split <;> omega)
  have r := sum_line b (fun i => edge t h ((a:Int)+i)) 2 (2*(a:Int)-(t-1)-h) (by
    intro i hi
    obtain ⟨lo,up⟩ := mem_indices.mp hi
    unfold edge mag
    unfold b a at *
    split <;> omega)
  have split := total_append a b (edge t h)
  rw [eq] at split
  have eq' : (a:Int)+b = t := by omega
  have parity : ((t:Int)%2 = 0 ∧ (t:Int)=2*a) ∨ ((t:Int)%2 = 1 ∧ (t:Int)=2*a+1) := by
    unfold a
    omega
  rcases parity with ⟨x,y⟩ | ⟨x,y⟩ <;> grind

theorem axis_sum (n N m t : Nat) (h : Int) (center : N = t + m + t) (fits : N ≤ n) :
    total n (axis N t h) =
      (t:Int)*t - (t:Int)%2 - 2*h*t + total m (fun i => axis N t h (t+i)) +
      ((n:Int)-N)*h := by
  let w := axis N t h
  have left : total t w = total t (edge t h) := by
    apply total_congr
    intro i hi
    obtain ⟨lo,up⟩ := mem_indices.mp hi
    have lt : i < N := by omega
    have le : i ≤ (N:Int)-1-i := by omega
    simp [w,axis,lt,Int.min_eq_left le]
  have right : total t (fun i => w (↑(t+m) + i)) = total t (edge t h) := by
    apply total_congr
    intro i hi
    obtain ⟨lo,up⟩ := mem_indices.mp hi
    have lt : (↑(t+m) : Int) + i < N := by omega
    have le : (N:Int)-1-(↑(t+m)+i) ≤ ↑(t+m)+i := by omega
    unfold w axis
    rw [ite_eq_left lt,Int.min_eq_right le]
    unfold edge mag
    split <;> split <;> omega
  have extra := sum_line (n-N) (fun i => w (N+i)) 0 h (by
    intro i hi
    have h0 := (mem_indices.mp hi).1
    simp [w,axis,show ¬ (N:Int)+i < N by omega])
  have front := total_append (t+m) t w
  rw [←center,total_append,right,left] at front
  have whole := total_append N (n-N) w
  rw [Nat.add_sub_of_le fits,front] at whole
  have edgeVal := edge_sum t h
  have cast : ((n-N : Nat):Int) = n-N := by omega
  rw [cast] at extra
  unfold w at *
  grind

theorem bill_nonneg (N t h : Int) (hn : 0 ≤ h) (f : Board) (i : Int) : 0 ≤ bill N t h f i := by
  have triangle : ∀ x y : Int,
      0 ≤ edge t h x + edge t h y + tent h (x-y) := by
    intro x y
    unfold edge tent mag
    split <;> split <;> split <;> omega
  have pick := triangle (min i (N-1-i)) (min (f i) (N-1-f i))
  have tx : 0 ≤ tent h (i-f i) := by unfold tent; omega
  have ty : 0 ≤ tent h (i+f i-(N-1)) := by unfold tent; omega
  unfold bill axis
  by_cases e : i < N ∧ f i < N
  · rw [ite_eq_left e.1,ite_eq_left e.2]
    have symm (a b : Int) (eq : a = b ∨ a = -b) : tent h a = tent h b := by
      unfold tent mag
      split <;> split <;> omega
    have pick2 :
        tent h (min i (N-1-i) - min (f i) (N-1-f i)) = tent h (i-f i) ∨
        tent h (min i (N-1-i) - min (f i) (N-1-f i)) = tent h (i+f i-(N-1)) := by
      by_cases e1 : i ≤ N-1-i <;> by_cases e2 : f i ≤ N-1-f i
      · left; apply symm; omega
      · right; apply symm; omega
      · right; apply symm; omega
      · left; apply symm; omega
    omega
  · unfold edge mag
    repeat first | omega | split

end Queens.ThresholdAssembly
