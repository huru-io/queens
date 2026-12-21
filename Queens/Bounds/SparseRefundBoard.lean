import Queens.Bounds.SparseOrderDelete
import Queens.Bounds.SparseRefundMatrix
import Queens.Bounds.SparseRefundIter

namespace Queens.SparseRefundBoard

open Queens.SparseDescent (total mono constant swap)
open Queens.SparseOrderCut (mass)
open Queens.SparseOrderPhysical (Sorted onLine cells rectangle mem_cells nodup_cells cells_sum)
open Queens.SparseOrderDelete (Pin Diag hit charge forbidden forbidden_length
  row_uniq col_uniq lift_sum rows cols free_axes Legal independent onBoard)
open Queens.SparseRefund (row col masked Nonneg Sparse MaxDeficit)

section
variable {m n : Nat} {r c : Nat → Int}

def k (m : Nat) := (m+63)/64
def A (m : Nat) : Int := 90475516 * (k m : Int)
def D (m : Nat) : Int := 64000420 * (k m : Int)
def weight (m i j : Nat) : Int := (SparseRefundMatrix.large (k m) i j : Int)

def axis (m : Nat) (x : Int) := A m - 63*6567168 ≤ x ∧ x ≤ A m

theorem padding (m : Nat) : m ≤ 64*k m ∧ 64*k m ≤ m+63 := by
  unfold k
  omega

theorem box {i j : Nat} (hi : i < m) (hj : j < m) :
    0 ≤ weight m i j ∧ weight m i j ≤ 6567168 := by
  have := padding m
  have h := SparseRefundMatrix.large_entries (k m) i j (by omega) (by omega)
  unfold weight
  omega

theorem trim (f : Nat → Nat)
    (cap : ∀ i, i < 64*k m → f i ≤ 6567168)
    (coarse : k m*90475516 ≤ SparseMatrix.total (64*k m) f ∧
      SparseMatrix.total (64*k m) f ≤ k m*90475516) :
    axis m (total (List.range m) (fun i => (f i : Int))) := by
  let N := 64*k m
  have side : m ≤ N ∧ N ≤ m+63 := padding m
  let ghost := (List.range (N-m)).map (fun i => m+i)
  have ext : List.range N = List.range m ++ ghost := by
    have h := List.range_add (n:=m) (m:=N-m)
    rwa [show m+(N-m) = N by omega] at h
  have bound : total ghost (fun i => (f i : Int)) ≤ 63*6567168 := by
    have h := mono ghost (fun i => (f i : Int)) (fun _ => 6567168) (by
      intro i hi
      have mem : i ∈ List.range N := by rw [ext]; exact List.mem_append.mpr (.inr hi)
      have := cap i (List.mem_range.mp mem)
      omega)
    rw [constant] at h
    have len : ghost.length = N-m := by simp [ghost]
    omega
  have nonneg : 0 ≤ total ghost (fun i => (f i : Int)) := by
    rw [lift_sum]; omega
  have eq : total (List.range N) (fun i => (f i : Int)) = (SparseMatrix.total N f : Int) :=
    lift_sum _ _
  rw [ext,SparseOrderCut.append] at eq
  unfold axis A
  unfold N at eq
  omega

theorem axes (m : Nat) :
    (∀ i ∈ List.range m, axis m (row (List.range m) (weight m) i)) ∧
    (∀ j ∈ List.range m, axis m (col (List.range m) (weight m) j)) := by
  have := padding m
  constructor
  · intro i hi
    have a := List.mem_range.mp hi
    exact trim (SparseRefundMatrix.large (k m) i)
      (fun j hj => (SparseRefundMatrix.large_entries _ i j (by omega) hj).2)
      (SparseRefundMatrix.large_rows _ i (by omega))
  · intro j hj
    have a := List.mem_range.mp hj
    exact trim (fun i => SparseRefundMatrix.large (k m) i j)
      (fun i hi => (SparseRefundMatrix.large_entries _ i j hi (by omega)).2)
      (SparseRefundMatrix.large_columns _ j (by omega))

def diag (m : Nat) (r c : Nat → Int) (d : Diag) :=
  cells r c d.1 d.2 (List.range m) (List.range m)

theorem member (d : Diag) (x : Nat × Nat) :
    x ∈ diag m r c d ↔ x.1 < m ∧ x.2 < m ∧ hit r c d x.1 x.2 := by
  simp only [diag,hit,mem_cells,List.mem_range]

theorem ordered (hr : Sorted m r) (hc : Sorted m c) (d : Diag) :
    (diag m r c d).Pairwise (fun x y => x.1 < y.1 ∧
      (if d.1 then y.2 < x.2 else x.2 < y.2)) := by
  have nd : (diag m r c d).Pairwise (· ≠ ·) :=
    nodup_cells List.nodup_range List.nodup_range _ _ _ _
  have weak : (diag m r c d).Pairwise (fun x y => x.1 ≤ y.1) := by
    unfold diag cells rectangle
    apply List.Pairwise.filter
    rw [List.pairwise_flatMap]
    constructor
    · intro i _
      rw [List.pairwise_map]
      exact List.pairwise_lt_range.imp (by simp)
    · apply List.pairwise_lt_range.imp
      intro i j h a ha b hb
      obtain ⟨u,_,rfl⟩ := List.mem_map.mp ha
      obtain ⟨v,_,rfl⟩ := List.mem_map.mp hb
      exact Nat.le_of_lt h
  apply List.Pairwise.imp_of_mem _ (weak.and nd)
  intro a b ha hb both
  obtain ⟨_,bi,ai⟩ := (member d _).mp ha
  obtain ⟨aj,bj,cj⟩ := (member d _).mp hb
  exact SparseOrderPhysical.step hr hc bi aj bj ai cj both.1 both.2

theorem matching (hr : Sorted m r) (hc : Sorted m c) (d : Diag) :
    ((diag m r c d).map Prod.fst).Nodup ∧ ((diag m r c d).map Prod.snd).Nodup := by
  have h := ordered hr hc d
  simp only [List.nodup_iff_pairwise_ne,List.pairwise_map]
  constructor
  · exact h.imp (fun h => Nat.ne_of_lt h.1)
  · apply h.imp
    intro a b e
    have := e.2
    split at this <;> omega

private def atRank (p : List (Nat × Nat)) (i : Nat) := p[i]?.getD (0,0)

private theorem enum (p : List (Nat × Nat)) :
    (List.range p.length).map (atRank p) = p := by
  apply List.ext_getElem (by simp)
  intro i _ hi
  simp [atRank,List.getElem?_eq_getElem hi]

theorem chain (hr : Sorted m r) (hc : Sorted m c) (hm : 0 < m) (d : Diag) :
    let p := diag m r c d
    (p.map (fun x => SparseRefundMatrix.large (k m) x.1 x.2)).sum ≤ k m * 64000420 := by
  intro p
  have size := padding m
  have inc : ∀ i j, i < j → j < p.length →
      (atRank p i).1 < (atRank p j).1 ∧
        (if d.1 then (atRank p j).2 < (atRank p i).2 else (atRank p i).2 < (atRank p j).2) := by
    intro i j ij hj
    have hi : i < p.length := by omega
    have ord := List.pairwise_iff_getElem.mp (ordered hr hc d) i j hi hj ij
    simpa [atRank,List.getElem?_eq_getElem hi,List.getElem?_eq_getElem hj] using ord
  have e := SparseRefundMatrix.large_chain (n:=p.length)
    (f:=fun i => (atRank p i).1) (g:=fun i => (atRank p i).2)
    (k:=k m) (by omega) (fun i j ij hj => (inc i j ij hj).1) (by
      cases eq : d.1
      · exact .inl (fun i j ij hj => by simpa [eq] using (inc i j ij hj).2)
      · exact .inr (fun i j ij hj => by simpa [eq] using (inc i j ij hj).2)) (by
      intro i hi
      have mem : atRank p i ∈ diag m r c d := by
        change atRank p i ∈ p
        simp [atRank,List.getElem?_eq_getElem hi]
      obtain ⟨a,b,_⟩ := (member d _).mp mem
      omega)
  have eq := congrArg (List.map (fun x => SparseRefundMatrix.large (k m) x.1 x.2)) (enum p)
  simp only [List.map_map,Function.comp_def] at eq
  exact Nat.le_trans (Nat.le_of_eq (congrArg List.sum eq.symm)) e

theorem line (hr : Sorted m r) (hc : Sorted m c) (hm : 0 < m) (d : Diag) :
    mass (List.range m) (List.range m)
      (fun i j => charge (hit r c d i j) (weight m i j)) ≤ D m := by
  unfold charge hit weight
  rw [cells_sum]
  have h := chain hr hc hm d
  dsimp only [diag] at h
  unfold D
  omega

def hole (pins : List Pin) (r c : Nat → Int) (i j : Nat) : Bool :=
  (forbidden pins).any fun d => hit r c d i j
def missing (m : Nat) (pins : List Pin) (r c : Nat → Int) :=
  masked (hole pins r c) (weight m)

theorem count (is : List Nat) (nd : is.Nodup) (pins : List Pin) (pred : Diag → Nat → Bool)
    (uniq : ∀ d, ∀ i ∈ is, ∀ j ∈ is, pred d i → pred d j → i = j) :
    ((is.filter (fun i => (forbidden pins).any (fun d => pred d i))).length : Int) ≤
      2*pins.length := by
  have b := SparseOrderDelete.local_bound is (forbidden pins) pred (fun _ => 10000000)
    nd (by intro i hi; omega) uniq pins.length (by rw [forbidden_length]; omega)
  let h := fun i => (forbidden pins).any (fun d => pred d i)
  have eq (xs : List Nat) : total xs (fun i => charge (h i) 10000000) =
      (xs.filter h).length * 10000000 := by
    induction xs with
    | nil => simp [total]
    | cons x xs ih =>
      change charge (h x) 10000000 + total xs (fun i => charge (h i) 10000000) = _
      rw [ih,List.filter_cons]
      cases h x <;> simp [charge] <;> omega
  rw [eq] at b
  change ((is.filter h).length:Int) ≤ _
  omega

theorem sparse (hr : Sorted m r) (hc : Sorted m c) (pins : List Pin) :
    Sparse (List.range m) (List.range m) (hole pins r c) (2*pins.length) := by
  constructor
  · intro i _
    exact count _ List.nodup_range pins (fun d j => hit r c d i j)
      (fun d _ hj _ hb => row_uniq hc d (List.mem_range.mp hj) (List.mem_range.mp hb))
  · intro j _
    exact count _ List.nodup_range pins (fun d i => hit r c d i j)
      (fun d _ hi _ ha => col_uniq hr d (List.mem_range.mp hi) (List.mem_range.mp ha))

theorem nonnegative (m : Nat) : Nonneg (List.range m) (List.range m) (weight m) :=
  fun _ hi _ hj => (box (List.mem_range.mp hi) (List.mem_range.mp hj)).1

theorem initial (m : Nat) (pins : List Pin) (r c : Nat → Int) :
    Nonneg (List.range m) (List.range m) (missing m pins r c) ∧
    Nonneg (List.range m) (List.range m) (fun i j => weight m i j - missing m pins r c i j) := by
  have s := SparseRefund.start _ (hole pins r c) (nonnegative m)
  exact ⟨s.1,s.2.1⟩

theorem max_deficit (hr : Sorted m r) (hc : Sorted m c) (pins : List Pin) :
    MaxDeficit (List.range m) (List.range m) (missing m pins r c) (2*pins.length*6567168) := by
  exact SparseRefundIter.Board.masked_cap (sparse hr hc pins) (by decide)
    (fun _ hi _ hj => (box (List.mem_range.mp hi) (List.mem_range.mp hj)).2)

theorem global (hr : Sorted m r) (hc : Sorted m c) (hm : 0 < m) (pins : List Pin) :
    mass (List.range m) (List.range m) (missing m pins r c) ≤ 2*pins.length*D m := by
  let ds := forbidden pins
  let is := List.range m
  have b := mono is _ _ (fun i hi => mono is _ _ (fun j hj =>
    (SparseOrderDelete.union ds (fun d => hit r c d i j) (weight m i j)
      (nonnegative m i hi j hj)).2))
  have t (i : Nat) : total is (fun j => total ds (fun d => charge (hit r c d i j) (weight m i j))) =
      total ds (fun d => total is (fun j => charge (hit r c d i j) (weight m i j))) := swap _ _ _
  simp only [t] at b
  rw [swap is ds] at b
  have e := mono ds _ (fun _ => D m) (fun d _ => line hr hc hm d)
  rw [constant,show ds.length = 2*pins.length from forbidden_length pins,Int.natCast_mul] at e
  exact Int.le_trans b e

theorem margin {p : Nat} (_hm : 0 < m)
    (rate : 32547040*p < 3309387*(m+p)) :
    2*(p:Int)*D m < (A m-D m)*((m:Int)-4*p) := by
  have kp : 0 < (k m : Int) := by unfold k; omega
  have a : 2*(p:Int)*64000420 < (90475516-64000420)*((m:Int)-4*p) := by omega
  have b := Int.mul_lt_mul_of_pos_right a kp
  unfold D A
  grind

theorem requested {p : Nat} (hm : 0 < m) (rate : 100000*p ≤ 10167*(m+p)) :
    2*(p:Int)*D m < (A m-D m)*((m:Int)-4*p) :=
  margin hm (by omega)

theorem diag_matching (hr : Sorted m r) (hc : Sorted m c) (d : Diag) :
    SparseRefund.Matching (List.range m) (List.range m) (diag m r c d) := by
  obtain ⟨a,b⟩ := matching hr hc d
  refine ⟨a,b,?_⟩
  intro z hz
  obtain ⟨i,j,_⟩ := (member d _).mp hz
  exact ⟨List.mem_range.mpr i,List.mem_range.mpr j⟩

theorem diag_weight (hr : Sorted m r) (hc : Sorted m c) (hm : 0 < m) (d : Diag) :
    SparseRefundIter.line (diag m r c d) (weight m) ≤ D m := by
  have cast (zs : List (Nat × Nat)) :
      SparseRefundIter.line zs (weight m) =
        ((zs.map fun x => SparseRefundMatrix.large (k m) x.1 x.2).sum : Nat) := by
    induction zs with
    | nil => rfl
    | cons x xs ih =>
      simp only [SparseRefundIter.line,total,weight,List.map_cons,List.sum_cons,Int.natCast_add]
        at ih ⊢
      rw [ih]
  rw [cast]
  have h := chain hr hc hm d
  dsimp only at h
  unfold D
  omega

end
/-- Inputs are ordinary zero-based pin lists. The strict rate implies m > 0. -/
structure Instance where
  n : Nat
  pins : List Pin
  ok : onBoard n pins
  safe : independent pins
  rate : 32547040*pins.length < 3309387*n

namespace Instance
variable (b : Instance)

def m := b.n-b.pins.length
def r := rows b.n b.pins
def c := cols b.n b.pins

theorem positive : 0 < b.m ∧ b.m+b.pins.length = b.n := by
  have := b.rate
  unfold m
  omega

theorem small : 8*b.pins.length ≤ b.m := by
  have := b.rate
  unfold m
  omega

theorem hr : Sorted b.m b.r := (free_axes b.n b.pins b.ok b.safe).1
theorem hc : Sorted b.m b.c := (free_axes b.n b.pins b.ok b.safe).2.1

def board : SparseRefundIter.Board Nat Nat where
  xs := List.range b.m
  ys := List.range b.m
  H := hole b.pins b.r b.c
  w := weight b.m
  m := b.m
  q := 2*b.pins.length
  B := 2*b.pins.length*6567168
  nx := by simp
  ny := by simp
  pos := by have := b.positive; omega
  q0 := by omega
  gap := by have := b.small; omega
  nonneg := nonnegative b.m
  holes := sparse b.hr b.hc b.pins
  initial := max_deficit b.hr b.hc b.pins

theorem legal {i j : Nat} (hi : i < b.m) (hj : j < b.m) :
    b.board.H i j = false ↔ Legal b.pins (b.r i) (b.c j) := by
  have free := (free_axes b.n b.pins b.ok b.safe).2.2
  have h := SparseOrderDelete.legal_iff b.pins free hi hj
  rw [Bool.not_eq_true] at h
  exact h.symm

theorem excluded (l : Nat) {i j : Nat} (hi : i < b.m) (hj : j < b.m)
    (forbidden : ¬Legal b.pins (b.r i) (b.c j)) :
    (b.board.run l).w i j = 0 := by
  apply (b.board.invariant l).avoids
  have h := (not_congr (b.legal hi hj)).mpr forbidden
  cases e : b.board.H i j <;> simp [e] at h ⊢

theorem seed_mass :
    mass b.board.xs b.board.ys b.board.seed.a ≤ 2*b.pins.length*D b.m :=
  global b.hr b.hc b.positive.1 b.pins

theorem seed_line (d : Diag) :
    SparseRefundIter.line (diag b.m b.r b.c d) b.board.seed.w ≤ D b.m := by
  refine Int.le_trans ?_ (diag_weight b.hr b.hc b.positive.1 d)
  unfold SparseRefundIter.line
  apply mono
  intro z hz
  obtain ⟨a,j⟩ := (diag_matching b.hr b.hc d).2.2 z hz
  have h := b.board.init.missing z.1 a z.2 j
  change weight b.m z.1 z.2 - b.board.seed.a z.1 z.2 ≤ weight b.m z.1 z.2
  omega

theorem run_line (d : Diag) (l : Nat) :
    SparseRefundIter.line (diag b.m b.r b.c d) (b.board.run l).w ≤
      b.board.m^l*D b.m + 2*(b.board.run l).t := by
  have a := (b.board.invariant l).diagonal _ (diag_matching b.hr b.hc d)
  have h := Int.mul_le_mul_of_nonneg_left (b.seed_line d)
    (Int.pow_nonneg (m:=l) (Int.le_of_lt b.board.pos))
  omega

theorem strict_margin :
    mass b.board.xs b.board.ys b.board.seed.a < (A b.m-D b.m)*(b.board.m-2*b.board.q) := by
  have h := margin (p:=b.pins.length) b.positive.1 (by rw [b.positive.2]; exact b.rate)
  have e : b.board.m-2*b.board.q = (b.m:Int)-4*b.pins.length := by
    change (b.m:Int)-2*(2*b.pins.length) = _
    omega
  rw [e]
  exact Int.lt_of_le_of_lt b.seed_mass h

/-- After ceiling(log₂ m) rounds, each axis differs from the common target
    by at most 63 ghost weights plus one final residual unit. -/
theorem final_axes :
    let z := b.board.m^b.board.rounds
    let s := b.board.run b.board.rounds
    (∀ i ∈ b.board.xs,
       z*(A b.m-64*6567168)+s.t ≤ row b.board.ys s.w i ∧
       row b.board.ys s.w i ≤ z*A b.m+s.t) ∧
    (∀ j ∈ b.board.ys,
       z*(A b.m-64*6567168)+s.t ≤ col b.board.xs s.w j ∧
       col b.board.xs s.w j ≤ z*A b.m+s.t) := by
  intro z s
  have q := b.small
  have small : 4*b.board.q ≤ b.board.m := by
    change 4*(2*b.pins.length) ≤ (b.m:Int)
    omega
  have init : b.board.B ≤ b.board.m*6567168 := by
    change 2*b.pins.length*6567168 ≤ (b.m:Int)*6567168
    omega
  have a := b.board.log_axes small (by decide) init
  have zpos : 0 ≤ z := Int.pow_nonneg (Int.le_of_lt b.board.pos)
  have combine (x y : Int) (orig : axis b.m x)
      (now : z*(x-6567168)+s.t ≤ y ∧ y ≤ z*x+s.t) :
      z*(A b.m-64*6567168)+s.t ≤ y ∧ y ≤ z*A b.m+s.t := by
    have lo : A b.m - 64*6567168 ≤ x-6567168 := by unfold axis at orig; omega
    have low := Int.mul_le_mul_of_nonneg_left lo zpos
    have high := Int.mul_le_mul_of_nonneg_left orig.2 zpos
    omega
  exact ⟨fun i hi => combine _ _ ((axes b.m).1 i hi) (a.1 i hi),
    fun j hj => combine _ _ ((axes b.m).2 j hj) (a.2 j hj)⟩

/-- A sufficient inequality on the seed implies an actual line margin g
    in the original integer units. -/
theorem final_line (g : Int)
    (slack : 2*b.pins.length*D b.m ≤
      (A b.m-D b.m-64*6567168-g)*(b.board.m-2*b.board.q)) (d : Diag) :
    let z := b.board.m^b.board.rounds
    let s := b.board.run b.board.rounds
    SparseRefundIter.line (diag b.m b.r b.c d) s.w + z*g ≤
      z*(A b.m-64*6567168)+s.t := by
  intro z s
  have zpos : 0 ≤ z := Int.pow_nonneg (Int.le_of_lt b.board.pos)
  have v := b.board.invariant b.board.rounds
  have pos : 0 < b.board.m-2*b.board.q := by
    change 0 < (b.m:Int)-2*(2*b.pins.length)
    have := b.small
    have := b.positive.1
    omega
  have t : s.t ≤ z*(A b.m-D b.m-64*6567168-g) := by
    apply Int.le_of_mul_le_mul_left _ pos
    have aa := SparseOrderCut.nonneg _ _ _ v.missing
    have ub := Int.le_trans b.seed_mass slack
    have hh := Int.mul_le_mul_of_nonneg_left ub zpos
    have left : (b.board.m-2*b.board.q)*s.t ≤ z*mass b.board.xs b.board.ys b.board.seed.a :=
      Int.le_trans (Int.le_add_of_nonneg_right aa) v.target
    refine Int.le_trans (Int.le_trans left hh) (Int.le_of_eq ?_)
    grind
  have cap : SparseRefundIter.line (diag b.m b.r b.c d) s.w ≤ z*D b.m + 2*s.t :=
    b.run_line d b.board.rounds
  rw [Int.mul_sub,Int.mul_sub,Int.mul_sub] at t
  rw [Int.mul_sub]
  omega

private theorem quantitative {g L : Int}
    (excess : L*b.n ≤ (90475516-64000420)*((b.n:Int)-5*b.pins.length) -
      2*b.pins.length*64000420)
    (room : 64*6567168+g ≤ L*(k b.m:Int)) (pay : 0 ≤ 64*6567168+g) :
    2*b.pins.length*D b.m ≤
      (A b.m-D b.m-64*6567168-g)*(b.board.m-2*b.board.q) := by
  have eq : b.board.m-2*b.board.q = (b.n:Int)-5*b.pins.length := by
    change (b.m:Int)-2*(2*b.pins.length) = _
    have := b.positive
    omega
  rw [eq]
  have a := Int.mul_le_mul_of_nonneg_right excess (Int.natCast_nonneg (k b.m))
  have h := Int.mul_le_mul_of_nonneg_right room (Int.natCast_nonneg b.n)
  have e := Int.mul_nonneg pay (Int.natCast_nonneg b.pins.length)
  unfold A D
  grind

theorem slack_10167 (density : 100000*b.pins.length ≤ 10167*b.n)
    (size : 21000000 ≤ b.m) :
    2*b.pins.length*D b.m ≤
      (A b.m-D b.m-64*6567168-20*b.m)*(b.board.m-2*b.board.q) := by
  have := padding b.m
  apply b.quantitative (L:=2635) <;> omega

theorem slack_10168 (density : 100000*b.pins.length ≤ 10168*b.n)
    (size : 2000000000 ≤ b.m) :
    2*b.pins.length*D b.m ≤
      (A b.m-D b.m-64*6567168-((b.m:Int)/5))*(b.board.m-2*b.board.q) := by
  have := padding b.m
  apply b.quantitative (L:=31) <;> omega

theorem gap_10167 (density : 100000*b.pins.length ≤ 10167*b.n)
    (size : 21000000 ≤ b.m) (d : Diag) :
    let z := b.board.m^b.board.rounds
    let s := b.board.run b.board.rounds
    SparseRefundIter.line (diag b.m b.r b.c d) s.w + z*(20*b.m) ≤
      z*(A b.m-64*6567168)+s.t :=
  b.final_line _ (b.slack_10167 density size) d

theorem gap_10168 (density : 100000*b.pins.length ≤ 10168*b.n)
    (size : 2000000000 ≤ b.m) (d : Diag) :
    let z := b.board.m^b.board.rounds
    let s := b.board.run b.board.rounds
    SparseRefundIter.line (diag b.m b.r b.c d) s.w + z*((b.m:Int)/5) ≤
      z*(A b.m-64*6567168)+s.t :=
  b.final_line _ (b.slack_10168 density size) d

theorem run_cell (l : Nat) {i j : Nat} (hi : i < b.m) (hj : j < b.m) :
    0 ≤ (b.board.run l).w i j ∧
      (b.board.run l).w i j ≤ b.board.m^l*(2*6567168) := by
  have ii : i ∈ b.board.xs := List.mem_range.mpr hi
  have jj : j ∈ b.board.ys := List.mem_range.mpr hj
  have v := b.board.invariant l
  have size := b.small
  have positive := b.positive
  have pos : 0 < b.board.m-2*b.board.q := by
    change 0 < (b.m:Int)-2*(2*b.pins.length)
    omega
  have budget : 2*b.board.B ≤ (b.board.m-2*b.board.q)*6567168 := by
    change 2*(2*b.pins.length*6567168) ≤ ((b.m:Int)-2*(2*b.pins.length))*6567168
    omega
  have maxSeed : b.board.seed.w i j ≤ 6567168 := by
    have := (box hi hj).2
    have := b.board.init.missing i ii j jj
    change weight b.m i j - b.board.seed.a i j ≤ _
    omega
  have first := Int.mul_le_mul_of_nonneg_left maxSeed (Int.le_of_lt pos)
  have start : (b.board.m-2*b.board.q)*b.board.seed.w i j + 2*b.board.B ≤
      (b.board.m-2*b.board.q)*(2*6567168) := by omega
  have upper := Int.mul_le_mul_of_nonneg_left start
    (Int.pow_nonneg (m:=l) (Int.le_of_lt b.board.pos))
  have Bpos : 0 ≤ b.board.B := by change (0:Int) ≤ 2*b.pins.length*6567168; omega
  have q0 := b.board.q0
  have rest := Int.mul_nonneg (Int.pow_nonneg (m:=l) (show 0 ≤ 2*b.board.q by omega)) Bpos
  have a := v.cell i ii j jj
  refine ⟨v.available i ii j jj, Int.le_of_mul_le_mul_left ?_ pos⟩
  rw [Int.mul_left_comm]
  exact Int.le_trans (Int.le_trans (Int.le_add_of_nonneg_right (show
    0 ≤ 2*((2*b.board.q)^l*b.board.B) by omega)) a) upper

end Instance

#print axioms axes
#print axioms matching
#print axioms line
#print axioms sparse
#print axioms initial
#print axioms max_deficit
#print axioms global
#print axioms requested
#print axioms Instance.board
#print axioms Instance.excluded
#print axioms Instance.seed_line
#print axioms Instance.run_line
#print axioms Instance.run_cell
#print axioms Instance.strict_margin
#print axioms Instance.final_axes
#print axioms Instance.final_line
#print axioms Instance.gap_10167
#print axioms Instance.gap_10168

end Queens.SparseRefundBoard
