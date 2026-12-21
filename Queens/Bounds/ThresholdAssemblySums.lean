import Queens.Bounds.ThresholdProduct
import Queens.Bounds.ThresholdBound
import Queens.Bounds.Threshold25

namespace Queens.ThresholdAssembly
open ThresholdProduct

variable {f g : Board} {n : Nat}

theorem idx_nd (n : Nat) : (indices n).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp fun h e => h (by omega))

theorem nd_map (h : ∀ i ∈ indices n, ∀ j ∈ indices n, i ≠ j → f i ≠ f j) :
    ((indices n).map f).Nodup :=
  List.pairwise_map.mpr ((idx_nd n).imp_of_mem (fun {i j} hi hj => h i hi j hj))

theorem perm_total (w : Board) {xs ys : List Int} (p : xs.Perm ys) :
    (xs.map w).sum = (ys.map w).sum := by
  induction p with
  | nil => rfl
  | cons _ _ ih => simp only [List.map_cons,List.sum_cons,ih]
  | swap => simp only [List.map_cons,List.sum_cons]; omega
  | trans _ _ ih ig => exact ih.trans ig

theorem columns (sol : Solution n f) (w : Board) :
    total n (fun i => w (f i)) = total n w := by
  have nd : ((indices n).map f).Nodup := by
    apply nd_map
    intro i hi j hj ne
    obtain ⟨li,ui⟩ := mem_indices.mp hi
    obtain ⟨lj,uj⟩ := mem_indices.mp hj
    exact (sol.2 i j li ui lj uj ne).1
  have sub : (indices n).map f ⊆ indices n := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨li,ui⟩ := mem_indices.mp hi
    exact mem_indices.mpr (sol.1 _ li ui)
  have perm : ((indices n).map f).Perm (indices n) := by
    apply (List.perm_ext_iff_of_nodup nd (idx_nd n)).mpr
    intro a
    refine ⟨fun h => sub h,?_⟩
    intro ha
    apply Classical.byContradiction
    intro missing
    have long := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
      (show a::(indices n).map f ⊆ indices n from
        fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (fun m => sub m))
    simp at long
    omega
  simpa only [total,List.map_map,Function.comp_def] using perm_total w perm

theorem sum_add (n : Nat) (f g : Board) :
    total n (fun i => f i + g i) = total n f + total n g := by
  simpa using total_linear n f g 1 1 0

theorem mono (h : ∀ i ∈ indices n, f i ≤ g i) : total n f ≤ total n g := by
  unfold total
  generalize indices n = xs at *
  induction xs with
  | nil => exact Int.le_refl _
  | cons i xs ih =>
    rw [List.forall_mem_cons] at h
    exact Int.add_le_add h.1 (ih h.2)

theorem sum_nonneg (h : ∀ i ∈ indices n, 0 ≤ f i) : 0 ≤ total n f := by
  have z : total n (fun _ => 0) = 0 := by
    have e := sum_line n (fun _ => 0) 0 0 (by simp)
    simp at e
    omega
  exact z ▸ mono (f := fun _ => 0) h

/-- Distinct labels cannot collect more than the sum of the entire positive support. -/
theorem support (w : Board) (pos : ∀ i, 0 ≤ w i) (xs ys : List Int)
    (nd : xs.Nodup) (covered : ∀ i ∈ xs, 0 < w i → i ∈ ys) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil =>
    clear covered nd
    induction ys with
    | nil => exact Int.le_refl _
    | cons a l ih => exact Int.add_nonneg (pos a) ih
  | cons i xs ih =>
    rw [List.nodup_cons] at nd
    rw [List.forall_mem_cons] at covered
    by_cases h : 0 < w i
    · obtain ⟨l,r,e⟩ := List.mem_iff_append.mp (covered.1 h)
      have le := ih (l ++ r) nd.2 (by
        intro j hj p
        have q := covered.2 j hj p
        have ne : j ≠ i := fun h => nd.1 (h ▸ hj)
        simpa [e,ne] using q)
      rw [e]
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at le ⊢
      omega
    · have le := ih ys nd.2 covered.2
      rw [List.map_cons,List.sum_cons]
      omega

def tent (h x : Int) := 2 * max 0 (h - mag x)

theorem tent_sum (h : Nat) :
    total (h+h) (fun i => tent h (i-h)) = 2*(h:Int)*h := by
  rw [total_append]
  have l := sum_line h (fun i => tent h (i-h)) 2 0 (by
    intro i hi
    obtain ⟨lo,up⟩ := mem_indices.mp hi
    unfold tent mag
    split <;> omega)
  have r := sum_line h (fun i => tent h ((h:Int)+i-h)) (-2) (2*h) (by
    intro i hi
    obtain ⟨lo,up⟩ := mem_indices.mp hi
    unfold tent mag
    split <;> omega)
  grind

theorem tent_bound (h : Nat)
    (different : ∀ i ∈ indices n, ∀ j ∈ indices n, i ≠ j → f i ≠ f j) :
    total n (fun i => tent h (f i)) ≤ 2*(h:Int)*h := by
  let labels := (indices n).map (fun i => f i + h)
  have nd : labels.Nodup := nd_map (by
    intro i hi j hj ne
    have := different i hi j hj ne
    omega)
  have le := support (fun i => tent h (i-h)) (by intro i; unfold tent; omega)
    labels (indices (h+h)) nd (by
      intro i _ hi
      rw [mem_indices]
      unfold tent mag at hi
      split at hi <;> omega)
  rw [← tent_sum h]
  simpa only [labels,total,List.map_map,Function.comp_def,Int.add_sub_cancel] using le

end Queens.ThresholdAssembly
