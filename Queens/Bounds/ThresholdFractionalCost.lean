import Queens.Bounds.ThresholdFractionalLines

namespace Queens.ThresholdFractional
open ThresholdProduct ThresholdAssembly

variable {n d N m t : Nat} {xs : Clues} {p : Board}

theorem axis_total (a : Label) (w : Board)
    (exact : ∀ i, load xs a i = if i ∈ indices n then d else 0) :
    (xs.map (fun x => w (a x))).sum = (d:Int) * total n w := by
  have perm : (xs.map a).Perm (copies d (indices n)) := by
    apply List.perm_iff_count.mpr
    intro i
    rw [count_copies,(idx_nd n).count]
    have e := exact i
    unfold load at e
    rw [e]
    split <;> simp
  have q := perm_total w perm
  rw [sum_copies,List.map_map] at q
  exact q

theorem count_bound (w : Board) (pos : ∀ i, 0 ≤ w i) (xs ys : List Int)
    (counts : ∀ i, 0 < w i → xs.count i ≤ ys.count i) :
    (xs.map w).sum ≤ (ys.map w).sum := by
  induction xs generalizing ys with
  | nil =>
    clear counts
    induction ys with
    | nil => exact Int.le_refl _
    | cons a l ih => exact Int.add_nonneg (pos a) ih
  | cons i xs ih =>
    by_cases h : 0 < w i
    · have hit : i ∈ ys := List.count_pos_iff.mp (Nat.lt_of_lt_of_le
        (List.count_pos_iff.mpr (by simp : i ∈ i :: xs)) (counts i h))
      obtain ⟨l,r,e⟩ := List.mem_iff_append.mp hit
      have le := ih (l ++ r) (by
        intro j hj
        have q := counts j hj
        rw [e,List.count_append,List.count_cons,List.count_cons] at q
        rw [List.count_append]
        omega)
      rw [e]
      simp only [List.map_append,List.map_cons,List.sum_append,List.sum_cons] at le ⊢
      omega
    · have le := ih ys (by
        intro j hj
        have q := counts j hj
        rw [List.count_cons] at q
        omega)
      rw [List.map_cons,List.sum_cons]
      omega

theorem diagonal_total (a : Label) (h : Nat) (M : Int) (cap : ∀ i, load xs a i ≤ d) :
    (xs.map (fun x => tent h (a x-M))).sum ≤ (d:Int) * (2*(h:Int)*h) := by
  let labels := (indices (h+h)).map (fun i => i-(h:Int)+M)
  let w := fun i => tent h (i-M)
  have nd : labels.Nodup := nd_map (by intro i _ j _ ne; omega)
  have le := count_bound w (by intro i; unfold w tent; omega)
    (xs.map a) (copies d labels) (by
      intro i hi
      have mem : i ∈ labels := by
        refine List.mem_map.mpr ⟨i-M+h,?_,by omega⟩
        rw [mem_indices]
        unfold w tent mag at hi
        split at hi <;> omega
      rw [count_copies,nd.count,ite_eq_left mem,Nat.mul_one]
      exact cap i)
  have triangular : (labels.map w).sum = 2*(h:Int)*h := by
    simpa only [labels,w,List.map_map,Function.comp_def,Int.add_sub_cancel,total] using tent_sum h
  rw [sum_copies,triangular,List.map_map] at le
  exact le

def price (N t h : Nat) (x : Square) :=
  axis N t h x.1 + axis N t h x.2 + tent h (diffLine x) + tent h (sumLine x - (N-1 : Int))

theorem price_nonneg (N t h : Nat) (x : Square) : 0 ≤ price N t h x :=
  bill_nonneg N t h (by omega) (fun _ => x.2) x.1

theorem full_upper (ok : Full n d xs) (N t h : Nat) :
    (xs.map (price N t h)).sum ≤
      (d:Int) * (2 * total n (axis N t h) + 4*(h:Int)*h) := by
  have add {A : Type} (ys : List A) (g k : A → Int) :
      (ys.map (fun x => g x + k x)).sum = (ys.map g).sum + (ys.map k).sum := by
    induction ys with
    | nil => rfl
    | cons x ys ih =>
      simp only [List.map_cons,List.sum_cons]
      omega
  have diff := diagonal_total diffLine h 0 ok.down
  simp only [Int.sub_zero] at diff
  have su := diagonal_total sumLine h ((N:Int)-1) ok.up
  unfold price
  rw [add,add,add,axis_total Prod.fst _ ok.row,axis_total Prod.snd _ ok.col]
  grind

theorem pinned_lower (sol : Solution m p) (center : N = t + m + t) (h : Nat) :
    2 * total m (fun i => axis N t h (t+i)) + 4*(m:Int)*h - 2 * energy m p ≤
    ((pins t m p).map (price N t h)).sum := by
  let f := fun i => (t:Int) + p (i-t)
  have embed : ∀ i ∈ indices m, f (t+i) = t+p i := by
    intro i _
    unfold f
    rw [show (t:Int)+i-t = i by omega]
  have eq : total m (fun i => bill N t h f (t+i)) =
      ((pins t m p).map (price N t h)).sum := by
    unfold pins
    rw [List.map_map]
    apply total_congr
    intro i hi
    simp only [Function.comp_def,bill,embed i hi,price,diffLine,sumLine]
  exact eq ▸ middle_lower sol center embed h

end Queens.ThresholdFractional
