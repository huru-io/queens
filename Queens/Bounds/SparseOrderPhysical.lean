import Queens.Bounds.SparseOrderNumbers
import Queens.Bounds.SparseOrderMatrix

namespace Queens.SparseOrderPhysical

open Queens.SparseDescent (total)
open Queens.SparseOrderCut (mass)
open Queens.SparseOrderNumbers (copies padding padded_chain)
open Queens.SparseOrderMatrix (large large_chain)

/-- Physical coordinates in rank order. Only the first m entries matter. -/
def Sorted (m : Nat) (r : Nat → Int) := ∀ i j, i < j → j < m → r i < r j

def onLine (r c : Nat → Int) (add : Bool) (d : Int) (i j : Nat) : Bool :=
  decide ((if add then r i + c j else r i - c j) = d)

def weight (m i j : Nat) : Int :=
  (large (copies m).toNat i j : Int)

def rectangle (xs ys : List Nat) : List (Nat × Nat) :=
  xs.flatMap fun i => ys.map fun j => (i,j)

/-- Filter in physical coordinates. The resulting pairs are still ranks. -/
def cells (r c : Nat → Int) (add : Bool) (d : Int) (xs ys : List Nat) :=
  (rectangle xs ys).filter fun x => onLine r c add d x.1 x.2

theorem mem_cells {r c : Nat → Int} {add : Bool} {d : Int} {xs ys : List Nat}
    {x : Nat × Nat} :
    x ∈ cells r c add d xs ys ↔ x.1 ∈ xs ∧ x.2 ∈ ys ∧ onLine r c add d x.1 x.2 := by
  rcases x with ⟨i,j⟩
  simp [cells, rectangle, and_assoc]

theorem nodup_cells {xs ys : List Nat} (hx : xs.Nodup) (hy : ys.Nodup)
    (r c : Nat → Int) (add : Bool) (d : Int) : (cells r c add d xs ys).Nodup := by
  unfold cells rectangle List.Nodup
  apply List.Pairwise.filter
  rw [List.pairwise_flatMap]
  constructor
  · intro i _
    rw [List.pairwise_map]
    exact List.Pairwise.imp (fun _ => by simp_all) hy
  · apply List.Pairwise.imp _ hx
    intro i j h a ha b hb
    obtain ⟨s,_,rfl⟩ := List.mem_map.mp ha
    obtain ⟨t,_,rfl⟩ := List.mem_map.mp hb
    simp [h]

variable {m : Nat} {r c : Nat → Int}

theorem Sorted.reflect_lt (hc : Sorted m c) {i j : Nat} (hi : i < m)
    (h : c i < c j) : i < j := by
  by_cases eq : i = j
  · subst j
    omega
  by_cases ok : i < j
  · exact ok
  have := hc j i (by omega) hi
  omega

theorem Sorted.injective (hc : Sorted m c) {i j : Nat} (hi : i < m) (hj : j < m)
    (h : c i = c j) : i = j := by
  by_cases hij : i < j
  · have := hc i j hij hj
    omega
  by_cases hji : j < i
  · have := hc j i hji hi
    omega
  omega

/-- On one ordinary diagonal, distinct cells ordered by row have strict ranks. -/
theorem step (hr : Sorted m r) (hc : Sorted m c) {add : Bool} {d : Int}
    {i j s t : Nat} (hj : j < m) (hs : s < m) (ht : t < m)
    (a : onLine r c add d i j) (b : onLine r c add d s t)
    (h : i ≤ s) (ne : (i,j) ≠ (s,t)) :
    i < s ∧ (if add then t < j else j < t) := by
  simp only [onLine, decide_eq_true_eq] at a b
  have lt : i < s := by
    by_cases e : i = s
    · subst s
      have eq : c j = c t := by cases add <;> simp_all <;> omega
      exact False.elim (ne (Prod.ext rfl (hc.injective hj ht eq)))
    omega
  have := hr i s lt hs
  refine ⟨lt, ?_⟩
  cases add
  · exact hc.reflect_lt hj (by simp at a b; omega)
  · exact hc.reflect_lt ht (by simp at a b; omega)

private def cmp (x y : Nat × Nat) : Bool := decide (x.1 ≤ y.1)

private theorem sorted (p : List (Nat × Nat)) :
    (p.mergeSort cmp).Pairwise (fun x y => x.1 ≤ y.1) := by
  have h := List.pairwise_mergeSort (le:=cmp)
    (by simp [cmp]; intros; omega) (by simp [cmp]; intros; omega) p
  simpa [cmp] using h

private def atRank (p : List (Nat × Nat)) (i : Nat) := p[i]?.getD (0,0)

private theorem enum (p : List (Nat × Nat)) :
    (List.range p.length).map (atRank p) = p := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [atRank, List.getElem?_eq_getElem hi]

private theorem perm_sum {as bs : List Nat} (h : as.Perm bs) : as.sum = bs.sum := by
  induction h with
  | nil => rfl
  | cons _ _ ih => simp [ih]
  | swap => simp [Nat.add_left_comm]
  | trans _ _ h k => exact Eq.trans h k

/-- Any distinct cells on a physical line, even listed in arbitrary order. -/
theorem arbitrary_chain (hr : Sorted m r) (hc : Sorted m c)
    {k : Nat} (hk : 0 < k) (size : m ≤ 64*k)
    (p : List (Nat × Nat)) (hp : p.Nodup)
    (add : Bool) (d : Int)
    (valid : ∀ x ∈ p, x.1 < m ∧ x.2 < m ∧ onLine r c add d x.1 x.2) :
    (p.map (fun x => large k x.1 x.2)).sum ≤ k * 362057146 := by
  let q := p.mergeSort cmp
  have perm : q.Perm p := List.mergeSort_perm p _
  have uq : q.Pairwise (· ≠ ·) := perm.symm.nodup hp
  have qvalid : ∀ i, i < q.length →
      (atRank q i).1 < m ∧ (atRank q i).2 < m ∧
      onLine r c add d (atRank q i).1 (atRank q i).2 := by
    intro i hi
    apply valid
    rw [←perm.mem_iff]
    simp [atRank, List.getElem?_eq_getElem hi]
  have move : ∀ i j, i < j → j < q.length →
      (atRank q i).1 < (atRank q j).1 ∧
      (if add then (atRank q j).2 < (atRank q i).2 else (atRank q i).2 < (atRank q j).2) := by
    intro i j ij hj
    have hi : i < q.length := by omega
    obtain ⟨_,bi,ai⟩ := qvalid i hi
    obtain ⟨aj,bj,cj⟩ := qvalid j hj
    have both := List.pairwise_iff_getElem.mp ((sorted p).and uq) i j hi hj ij
    apply step hr hc bi aj bj ai cj
    · simpa [atRank, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using both.1
    · change atRank q i ≠ atRank q j
      simpa [atRank, List.getElem?_eq_getElem hi, List.getElem?_eq_getElem hj] using both.2
  rw [←perm_sum (perm.map (fun x => large k x.1 x.2))]
  have eq : (q.map (fun x => large k x.1 x.2)).sum =
      Queens.SparseMatrix.total q.length (fun i => large k (atRank q i).1 (atRank q i).2) := by
    have h := congrArg (List.map (fun x => large k x.1 x.2)) (enum q)
    simp only [List.map_map, Function.comp_def] at h
    exact congrArg List.sum h.symm
  rw [eq]
  refine large_chain (f:=fun i => (atRank q i).1) (g:=fun i => (atRank q i).2)
    hk (fun i j ij hj => (move i j ij hj).1) ?_ ?_
  · cases add
    · exact .inl (fun i j ij hj => (move i j ij hj).2)
    · exact .inr (fun i j ij hj => (move i j ij hj).2)
  · intro i hi
    obtain ⟨a,b,_⟩ := qvalid i hi
    omega

theorem cells_sum (r c : Nat → Int) (xs ys : List Nat) (add : Bool) (d : Int)
    (w : Nat → Nat → Nat) :
    mass xs ys (fun i j => if onLine r c add d i j then (w i j : Int) else 0) =
      (((cells r c add d xs ys).map fun x => w x.1 x.2).sum : Int) := by
  have row (i : Nat) :
      total ys (fun j => if onLine r c add d i j then (w i j : Int) else 0) =
        (((cells r c add d [i] ys).map fun x => w x.1 x.2).sum : Int) := by
    induction ys with
    | nil => simp [cells, rectangle, total]
    | cons j ys ih =>
      simp only [total, cells, rectangle, List.flatMap_cons, List.flatMap_nil, List.append_nil,
        List.map_cons, List.sum_cons] at ih ⊢
      by_cases hit : onLine r c add d i j = true <;> simp [hit, ih]
  induction xs with
  | nil => simp [cells, rectangle, total, mass]
  | cons i xs ih =>
    have split : cells r c add d (i::xs) ys = cells r c add d [i] ys ++ cells r c add d xs ys := by
      simp [cells, rectangle]
    rw [split, List.map_append, List.sum_append, Int.natCast_add, ←row, ←ih]
    simp [mass, total]

/-- Double total on any rectangle of distinct ranks, in the units used by the cut proof. -/
theorem line (hr : Sorted m r) (hc : Sorted m c) (hm : 6300000 ≤ (m : Int))
    (xs ys : List Nat) (hx : xs.Nodup) (hy : ys.Nodup)
    (bx : ∀ i ∈ xs, i < m) (by' : ∀ j ∈ ys, j < m) (add : Bool) (d : Int) :
    mass xs ys (fun i j => if onLine r c add d i j then weight m i j else 0) ≤
      copies m * 362057600 := by
  obtain ⟨pos,bound,_⟩ := padding hm
  unfold weight
  rw [cells_sum]
  have h := arbitrary_chain hr hc (k:=(copies m).toNat) (by omega) (by omega)
    _ (nodup_cells hx hy r c add d) add d (by
      intro x hx
      obtain ⟨a,b,e⟩ := mem_cells.mp hx
      exact ⟨bx _ a, by' _ b, e⟩)
  omega

theorem full_line (hr : Sorted m r) (hc : Sorted m c) (hm : 6300000 ≤ (m : Int))
    (add : Bool) (d : Int) :
    mass (List.range m) (List.range m)
      (fun i j => if onLine r c add d i j then weight m i j else 0) ≤ 5657300 * (m : Int) :=
  padded_chain hm (line hr hc hm _ _ List.nodup_range List.nodup_range
    (fun _ h => List.mem_range.mp h) (fun _ h => List.mem_range.mp h) add d)

/-- Ordinary finite coordinate lists, with any value outside their valid ranks. -/
def coords (xs : List Int) (i : Nat) := xs[i]?.getD 0

theorem sorted_coords {xs : List Int} (order : xs.Pairwise (· < ·))
    (size : xs.length = m) : Sorted m (coords xs) := by
  intro i j ij hj
  have a : i < xs.length := by omega
  have b : j < xs.length := by omega
  simpa [coords, List.getElem?_eq_getElem a, List.getElem?_eq_getElem b] using
    List.pairwise_iff_getElem.mp order i j a b ij

theorem physical_line (rs cs : List Int) (hr : rs.Pairwise (· < ·))
    (hc : cs.Pairwise (· < ·)) (nr : rs.length = m) (nc : cs.length = m)
    (hm : 6300000 ≤ (m : Int)) (add : Bool) (d : Int) :
    (((cells (coords rs) (coords cs) add d (List.range m) (List.range m)).map
      (fun x => large (copies m).toNat x.1 x.2)).sum : Int) ≤ 5657300 * (m : Int) := by
  rw [←cells_sum]
  exact full_line (sorted_coords hr nr) (sorted_coords hc nc) hm add d

#print axioms physical_line
#print axioms arbitrary_chain
#print axioms cells_sum
#print axioms line
#print axioms full_line

end Queens.SparseOrderPhysical
