import Queens.Bounds.Queens
import Queens.Bounds.SparseOrderPhysical

namespace Queens.SparseOrderDelete

open Queens.SparseDescent (total mono constant swap perm_mass)
open Queens.SparseOrderCut (mass)
open Queens.SparseOrderNumbers (axis copies)

variable {D : Type}

def charge (test : Bool) (w : Int) : Int := if test then w else 0

def deleted (ds : List D) (hit : D → Nat → Nat → Bool) (w : Nat → Nat → Int)
    (i j : Nat) := charge (ds.any fun d => hit d i j) (w i j)

theorem union (ds : List D) (f : D → Bool) (w : Int) (hw : 0 ≤ w) :
    0 ≤ charge (ds.any f) w ∧ charge (ds.any f) w ≤ total ds (fun d => charge (f d) w) := by
  induction ds with
  | nil => simp [charge,total]
  | cons d ds ih =>
    simp only [total,List.map_cons,List.sum_cons,List.any_cons] at ih ⊢
    cases f d <;> cases h : ds.any f <;> simp [h,charge] at ih ⊢ <;> omega

theorem unique_charge (is : List Nat) (hit : Nat → Bool) (w : Nat → Int) (nd : is.Nodup)
    (bound : ∀ i ∈ is, w i ≤ 10000000)
    (uniq : ∀ i ∈ is, ∀ j ∈ is, hit i → hit j → i = j) :
    total is (fun i => charge (hit i) (w i)) ≤ 10000000 := by
  induction is with
  | nil => simp [total]
  | cons a is ih =>
    obtain ⟨out,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨cap,bound⟩ := List.forall_mem_cons.mp bound
    change charge (hit a) (w a) + total is (fun i => charge (hit i) (w i)) ≤ _
    cases e : hit a with
    | false =>
      simpa [charge] using ih nd bound (fun i hi j hj =>
        uniq i (List.mem_cons.mpr (.inr hi)) j (List.mem_cons.mpr (.inr hj)))
    | true =>
      have z : total is (fun i => charge (hit i) (w i)) ≤ 0 := by
        have t : total is (fun _ => 0) = 0 := by rw [constant,Int.mul_zero]
        refine Int.le_trans ?_ (Int.le_of_eq t)
        apply mono
        intro i hi
        have b : ¬ hit i := fun f =>
          out ((uniq i (List.mem_cons.mpr (.inr hi)) a List.mem_cons_self f e) ▸ hi)
        simp [charge,b]
      simp only [charge,↓reduceIte] at z ⊢
      omega

theorem local_bound (is : List Nat) (ds : List D) (hit : D → Nat → Bool) (w : Nat → Int)
    (nd : is.Nodup) (box : ∀ i ∈ is, 0 ≤ w i ∧ w i ≤ 10000000)
    (uniq : ∀ d, ∀ i ∈ is, ∀ j ∈ is, hit d i → hit d j → i = j)
    (p : Int) (count : (ds.length : Int) ≤ 2*p) :
    total is (fun i => charge (ds.any (fun d => hit d i)) (w i)) ≤ 10000000*(2*p) := by
  have a := mono is _ _ (fun i hi => (union ds (fun d => hit d i) (w i) (box i hi).1).2)
  rw [swap] at a
  refine Int.le_trans a (SparseOrderNumbers.local_charge ds _ count ?_)
  intro d _
  exact unique_charge is (hit d) w nd (fun i hi => (box i hi).2) (uniq d)

theorem global_bound (xs ys : List Nat) (ds : List D) (hit : D → Nat → Nat → Bool)
    (w : Nat → Nat → Int) (box : ∀ i ∈ xs, ∀ j ∈ ys, 0 ≤ w i j)
    (m p : Int) (large : 6300000 ≤ m) (count : (ds.length : Int) ≤ 2*p)
    (cap : ∀ d, mass xs ys (fun i j => charge (hit d i j) (w i j)) ≤ copies m * 362057600) :
    mass xs ys (deleted ds hit w) ≤ 2*p*(5657300*m) := by
  have b := mono xs _ _ (fun i hi =>
    mono ys _ _ (fun j hj => (union ds (fun d => hit d i j) (w i j) (box i hi j hj)).2))
  have c (i : Nat) : total ys (fun j => total ds (fun d => charge (hit d i j) (w i j))) =
      total ds (fun d => total ys (fun j => charge (hit d i j) (w i j))) := swap _ _ _
  simp only [c] at b
  rw [swap xs ds] at b
  exact Int.le_trans b (SparseOrderNumbers.global large ds _ count (fun d _ => cap d))

theorem lift_sum (is : List Nat) (f : Nat → Nat) :
    total is (fun i => (f i : Int)) = ((is.map f).sum : Nat) := by
  induction is with
  | nil => rfl
  | cons i is ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.natCast_add] at ih ⊢
    rw [ih]

variable {m : Nat}

theorem padded_size (large : 6300000 ≤ (m : Int)) :
    m ≤ 64*(copies m).toNat ∧ 64*(copies m).toNat ≤ m+63 := by
  have := SparseOrderNumbers.padding large
  omega

theorem trim (is : List Nat) (f : Nat → Nat)
    (large : 6300000 ≤ (m : Int)) (per : is.Perm (List.range m))
    (cell : ∀ i, i < 64*(copies m).toNat → f i ≤ 10000000)
    (row : (copies m).toNat*478746914 ≤ SparseMatrix.total (64*(copies m).toNat) f ∧
      SparseMatrix.total (64*(copies m).toNat) f ≤ (copies m).toNat*478746924) :
    axis m (total is (fun i => (f i : Int))) := by
  let N := 64*(copies m).toNat
  have side : m ≤ N ∧ N ≤ m+63 := padded_size large
  let ghost := (List.range (N-m)).map (fun i => m+i)
  have ext : List.range N = List.range m ++ ghost := by
    have h := List.range_add (n:=m) (m:=N-m)
    rwa [show m+(N-m) = N by omega] at h
  have bound : total ghost (fun i => (f i : Int)) ≤ 63*10000000 := by
    have h := mono ghost (fun i => (f i : Int)) (fun _ => 10000000) (by
      intro i hi
      have mem : i ∈ List.range N := by rw [ext]; exact List.mem_append.mpr (.inr hi)
      have := cell i (List.mem_range.mp mem)
      omega)
    rw [constant] at h
    have len : ghost.length = N-m := by simp [ghost]
    omega
  have nonneg : 0 ≤ total ghost (fun i => (f i : Int)) := by
    rw [lift_sum]
    omega
  have eq : total (List.range N) (fun i => (f i : Int)) = (SparseMatrix.total N f : Int) :=
    lift_sum _ _
  rw [ext,SparseOrderCut.append] at eq
  rw [perm_mass _ per]
  have pos := SparseOrderNumbers.padding large
  unfold axis
  unfold N at eq
  omega

open Queens.SparseOrderPhysical (weight Sorted onLine line)

theorem axis_row (large : 6300000 ≤ (m : Int)) (is : List Nat) (per : is.Perm (List.range m))
    {i : Nat} (hi : i < m) : axis m (total is (weight m i)) := by
  have b := padded_size large
  exact trim is (SparseOrderMatrix.large (copies m).toNat i) large per
    (fun j hj => (SparseOrderMatrix.large_entries _ i j (by omega) hj).2)
    (SparseOrderMatrix.large_rows _ i (by omega))

theorem axis_col (large : 6300000 ≤ (m : Int)) (is : List Nat) (per : is.Perm (List.range m))
    {j : Nat} (hj : j < m) : axis m (total is (fun i => weight m i j)) := by
  have b := padded_size large
  exact trim is (fun i => SparseOrderMatrix.large (copies m).toNat i j) large per
    (fun i hi => (SparseOrderMatrix.large_entries _ i j hi (by omega)).2)
    (SparseOrderMatrix.large_columns _ j (by omega))

theorem in_box (large : 6300000 ≤ (m : Int)) {i j : Nat} (hi : i < m) (hj : j < m) :
    4200000 ≤ weight m i j ∧ weight m i j ≤ 10000000 := by
  have b := padded_size large
  have := SparseOrderMatrix.large_entries (copies m).toNat i j (by omega) (by omega)
  unfold weight
  omega

variable {r c : Nat → Int}

abbrev Diag := Bool × Int
def hit (r c : Nat → Int) (d : Diag) := onLine r c d.1 d.2

theorem col_uniq (hr : Sorted m r) (d : Diag) {i j a : Nat} (hi : i < m) (ha : a < m)
    (x : hit r c d i j) (y : hit r c d a j) : i = a := by
  apply hr.injective hi ha
  unfold hit onLine at x y
  simp only [decide_eq_true_eq] at x y
  cases e : d.1 <;> simp [e] at x y <;> omega

theorem row_uniq (hc : Sorted m c) (d : Diag) {i j b : Nat} (hj : j < m) (hb : b < m)
    (x : hit r c d i j) (y : hit r c d i b) : j = b := by
  apply hc.injective hj hb
  unfold hit onLine at x y
  simp only [decide_eq_true_eq] at x y
  cases e : d.1 <;> simp [e] at x y <;> omega

/-- A cut after removing the union of the given physical diagonals.
    Both permutations list retained ranks before omitted ranks. -/
theorem diagonal_cut (hr : Sorted m r) (hc : Sorted m c) (large : 6300000 ≤ (m : Int))
    (xs us ys vs : List Nat)
    (px : (xs ++ us).Perm (List.range m)) (py : (ys ++ vs).Perm (List.range m))
    (ds : List Diag) (p : Int) (count : (ds.length : Int) ≤ 2*p)
    (limit : 10000000*(2*p) ≤ 1822720*m) :
    5657600*(m:Int)*((xs.length:Int)+ys.length-m) ≤ mass xs ys
      (fun i j => weight m i j - deleted ds (hit r c) (weight m) i j) := by
  have nx := px.symm.nodup List.nodup_range
  have ny := py.symm.nodup List.nodup_range
  have bx : ∀ i ∈ xs ++ us, i < m := fun _ h => List.mem_range.mp (px.subset h)
  have by' : ∀ j ∈ ys ++ vs, j < m := fun _ h => List.mem_range.mp (py.subset h)
  have box (i) (hi : i ∈ xs ++ us) (j) (hj : j ∈ ys ++ vs) :
      0 ≤ weight m i j ∧ weight m i j ≤ 10000000 := by
    have := in_box large (bx i hi) (by' j hj)
    omega
  apply SparseOrderNumbers.capacity xs us ys vs (weight m) _ large limit
  · exact fun _ hj => axis_col large _ px (by' _ hj)
  · exact fun _ hi => axis_row large _ py (bx _ hi)
  · exact fun i hi j hj => (in_box large (bx i (List.mem_append.mpr (.inr hi)))
      (by' j (List.mem_append.mpr (.inr hj)))).1
  · intro i hi j hj
    exact (union ds _ _ (box i hi j hj).1).1
  · intro j hj
    exact local_bound _ ds (fun d i => hit r c d i j) (fun i => weight m i j) nx
      (fun i hi => box i hi j (List.mem_append.mpr (.inl hj)))
      (fun d _ hi _ ha => col_uniq hr d (bx _ hi) (bx _ ha)) p count
  · intro i hi
    exact local_bound _ ds (fun d j => hit r c d i j) (weight m i) ny
      (box i (List.mem_append.mpr (.inl hi)))
      (fun d _ hj _ hb => row_uniq hc d (by' _ hj) (by' _ hb)) p count
  · exact global_bound _ _ ds (hit r c) (weight m) (fun i hi j hj => (box i hi j hj).1)
      m p large count (fun d => SparseOrderPhysical.line hr hc large _ _ nx ny bx by' d.1 d.2)
  · have := px.length_eq
    simp only [List.length_append,List.length_range] at this
    omega
  · have := py.length_eq
    simp only [List.length_append,List.length_range] at this
    omega

abbrev Pin := Int × Int

def forbidden (pins : List Pin) : List Diag :=
  pins.flatMap fun a => [(true,a.1+a.2),(false,a.1-a.2)]

theorem forbidden_length (pins : List Pin) :
    (forbidden pins).length = 2*pins.length := by
  induction pins with
  | nil => rfl
  | cons p ps ih =>
    simp only [forbidden,List.flatMap_cons,List.length_cons,List.length_nil,
      List.length_append] at ih ⊢
    omega

def Legal (pins : List Pin) (x y : Int) :=
  ∀ a ∈ pins, x ≠ a.1 ∧ Queens.Safe x y a.1 a.2

instance (pins : List Pin) (x y : Int) : Decidable (Legal pins x y) := by
  unfold Legal Queens.Safe
  infer_instance

def free (pins : List Pin) (r c : Nat → Int) (m : Nat) :=
  ∀ a ∈ pins, (∀ i, i < m → r i ≠ a.1) ∧ (∀ j, j < m → c j ≠ a.2)

theorem legal_iff (pins : List Pin) (axes : free pins r c m) {i j : Nat}
    (hi : i < m) (hj : j < m) :
    Legal pins (r i) (c j) ↔
      ¬ (forbidden pins).any (fun d => hit r c d i j) = true := by
  simp only [Legal,Queens.Safe,List.any_eq_true,forbidden,List.mem_flatMap,
    List.mem_cons,List.not_mem_nil,or_false]
  constructor
  · rintro ok ⟨d,⟨a,ha,hd⟩,cross⟩
    have b := (ok a ha).2.2
    rcases hd with rfl|rfl <;> simp [hit, onLine] at cross <;> omega
  · intro h a ha
    refine ⟨(axes a ha).1 i hi,(axes a ha).2 j hj,?_,?_⟩
    · intro eq
      exact h ⟨(true,a.1+a.2),⟨a,ha,.inl rfl⟩,by simp [hit,onLine,eq]⟩
    · intro eq
      exact h ⟨(false,a.1-a.2),⟨a,ha,.inr rfl⟩,by simp [hit,onLine,eq]⟩

def allowed (m : Nat) (r c : Nat → Int) (pins : List Pin) (i j : Nat) :=
  if Legal pins (r i) (c j) then weight m i j else 0

theorem allowed_eq (pins : List Pin) (axes : free pins r c m) {i j : Nat}
    (hi : i < m) (hj : j < m) :
    allowed m r c pins i j = weight m i j - deleted (forbidden pins) (hit r c) (weight m) i j := by
  unfold allowed deleted charge
  have eq := legal_iff pins axes hi hj
  split <;> split <;> first | omega | simp_all

theorem pin_cut (hr : Sorted m r) (hc : Sorted m c) (large : 6300000 ≤ (m : Int))
    (xs us ys vs : List Nat)
    (px : (xs ++ us).Perm (List.range m)) (py : (ys ++ vs).Perm (List.range m))
    (pins : List Pin) (axes : free pins r c m)
    (rate : 17049*pins.length ≤ 1424*(m+pins.length)) :
    5657600*(m:Int)*((xs.length:Int)+ys.length-m) ≤ mass xs ys (allowed m r c pins) := by
  have count : ((forbidden pins).length : Int) ≤ 2*(pins.length:Int) := by
    rw [forbidden_length]; omega
  have limit := SparseOrderNumbers.rate (m:=(m:Int)) (p:=(pins.length:Int))
    (n:=(m:Int)+pins.length) (by omega) (by omega)
  refine Int.le_trans (diagonal_cut hr hc large xs us ys vs px py (forbidden pins)
    pins.length count limit) (Int.le_of_eq ?_)
  unfold mass total
  apply congrArg List.sum
  apply List.map_congr_left
  intro i hi
  apply congrArg List.sum
  apply List.map_congr_left
  intro j hj
  exact (allowed_eq pins axes
    (List.mem_range.mp (px.subset (List.mem_append.mpr (.inl hi))))
    (List.mem_range.mp (py.subset (List.mem_append.mpr (.inl hj))))).symm

theorem network_cut (hr : Sorted m r) (hc : Sorted m c) (large : 6300000 ≤ (m : Int))
    (xs us ys vs : List Nat)
    (px : (xs ++ us).Perm (List.range m)) (py : (ys ++ vs).Perm (List.range m))
    (pins : List Pin) (axes : free pins r c m)
    (rate : 17049*pins.length ≤ 1424*(m+pins.length)) :
    5657600*(m:Int)*m ≤
      5657600*(m:Int)*((us.length:Int)+vs.length) + mass xs ys (allowed m r c pins) := by
  have h := pin_cut hr hc large xs us ys vs px py pins axes rate
  have a := px.length_eq
  have b := py.length_eq
  simp only [List.length_append,List.length_range] at a b
  rw [show (xs.length:Int)+ys.length-m = m-((us.length:Int)+vs.length) by omega,Int.mul_sub] at h
  omega

open Queens.SparseOrderPhysical (coords sorted_coords)

def board (n : Nat) : List Int := (List.range n).map fun i : Nat => (i : Int)
def residual (n : Nat) (used : List Int) := (board n).filter fun v => decide (v ∉ used)

theorem board_order (n : Nat) : (board n).Pairwise (· < ·) := by
  unfold board
  rw [List.pairwise_map]
  exact List.pairwise_lt_range.imp (by intros; omega)

theorem residual_mem (n : Nat) (used : List Int) (v : Int) :
    v ∈ residual n used ↔ 0 ≤ v ∧ v < n ∧ v ∉ used := by
  simp only [residual,board,List.mem_filter,List.mem_map,List.mem_range,decide_eq_true_eq]
  constructor
  · rintro ⟨⟨a,ha,e⟩,out⟩
    exact ⟨by omega,by omega,out⟩
  · rintro ⟨lo,hi,out⟩
    exact ⟨⟨v.toNat,by omega,by omega⟩,out⟩

theorem residual_axis (n : Nat) (used : List Int) (nd : used.Nodup)
    (bounds : ∀ v ∈ used, 0 ≤ v ∧ v < n) :
    (residual n used).length = n-used.length ∧
    Sorted (n-used.length) (coords (residual n used)) ∧
    ∀ i, i < n-used.length → coords (residual n used) i ∉ used := by
  have ord := board_order n
  have simple : (board n).Nodup := by
    rw [List.nodup_iff_pairwise_ne]
    exact ord.imp (by intros; omega)
  let f := fun v => decide (v ∉ used)
  have p : ((board n).filter (fun v => !f v)).Perm used := by
    apply (List.perm_ext_iff_of_nodup (List.filter_sublist.nodup simple) nd).mpr
    intro v
    simp [f]
    intro hv
    obtain ⟨lo,hi⟩ := bounds _ hv
    exact List.mem_map.mpr ⟨v.toNat,List.mem_range.mpr (by omega),by omega⟩
  have count := (List.filter_append_perm f (board n)).length_eq
  rw [List.length_append,p.length_eq] at count
  have len : (board n).length = n := by simp [board]
  have size : (residual n used).length = n-used.length := by
    change ((board n).filter f).length = _
    omega
  refine ⟨size,sorted_coords (ord.filter _) size,?_⟩
  intro i hi
  have h : i < (residual n used).length := by omega
  have mem : coords (residual n used) i ∈ residual n used := by
    simp [coords,List.getElem?_eq_getElem h]
  exact ((residual_mem _ _ _).mp mem).2.2

def onBoard (n : Nat) (pins : List Pin) :=
  ∀ a ∈ pins, (0 ≤ a.1 ∧ a.1 < n) ∧ (0 ≤ a.2 ∧ a.2 < n)
def independent (pins : List Pin) :=
  pins.Pairwise (fun a b => a.1 ≠ b.1 ∧ Queens.Safe a.1 a.2 b.1 b.2)
def rows (n : Nat) (pins : List Pin) := coords (residual n (pins.map Prod.fst))
def cols (n : Nat) (pins : List Pin) := coords (residual n (pins.map Prod.snd))

theorem free_axes (n : Nat) (pins : List Pin) (ok : onBoard n pins)
    (safe : independent pins) :
    Sorted (n-pins.length) (rows n pins) ∧ Sorted (n-pins.length) (cols n pins) ∧
    free pins (rows n pins) (cols n pins) (n-pins.length) := by
  have axes (f : Pin → Int) (nd : (pins.map f).Nodup) (b : ∀ a ∈ pins, 0 ≤ f a ∧ f a < n) :
      Sorted (n-pins.length) (coords (residual n (pins.map f))) ∧
      ∀ i, i < n-pins.length → coords (residual n (pins.map f)) i ∉ pins.map f := by
    have h := residual_axis n (pins.map f) nd (by
      intro v hv
      obtain ⟨a,ha,rfl⟩ := List.mem_map.mp hv
      exact b a ha)
    simpa only [List.length_map] using h.2
  unfold independent at safe
  obtain ⟨hr,fr⟩ := axes Prod.fst (by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact safe.imp (fun h => h.1)) (fun a ha => (ok _ ha).1)
  obtain ⟨hc,fc⟩ := axes Prod.snd (by
    rw [List.nodup_iff_pairwise_ne,List.pairwise_map]
    exact safe.imp (fun h => h.2.1)) (fun a ha => (ok _ ha).2)
  refine ⟨hr,hc,?_⟩
  intro a ha
  exact ⟨fun i hi e => fr i hi (List.mem_map.mpr ⟨a,ha,e.symm⟩),
    fun j hj e => fc j hj (List.mem_map.mpr ⟨a,ha,e.symm⟩)⟩

/-- Every source/sink cut for the actual n by n board after deleting the pins'
    rows and columns and masking all diagonal attacks. -/
theorem board_cut (n : Nat) (pins : List Pin) (ok : onBoard n pins)
    (safe : independent pins) (size : 6300000 ≤ n-pins.length)
    (rate : 17049*pins.length ≤ 1424*n)
    (xs us ys vs : List Nat)
    (px : (xs ++ us).Perm (List.range (n-pins.length)))
    (py : (ys ++ vs).Perm (List.range (n-pins.length))) :
    let m := n-pins.length
    5657600*(m:Int)*m ≤ 5657600*(m:Int)*((us.length:Int)+vs.length) +
      mass xs ys (allowed m (rows n pins) (cols n pins) pins) := by
  obtain ⟨hr,hc,free⟩ := free_axes n pins ok safe
  exact network_cut hr hc (by omega) xs us ys vs px py pins free (by omega)

/-- Every matrix dominated by the surviving capacities inherits the
    strict diagonal slack, independently of whether its axes are full. -/
theorem dominated_line (n : Nat) (pins : List Pin) (ok : onBoard n pins)
    (safe : independent pins) (size : 6300000 ≤ n-pins.length)
    (F : Nat → Nat → Int)
    (cap : ∀ i, i < n-pins.length → ∀ j, j < n-pins.length →
      F i j ≤ allowed (n-pins.length) (rows n pins) (cols n pins) pins i j)
    (add : Bool) (d : Int) :
    let m := n-pins.length
    mass (List.range m) (List.range m)
      (fun i j => if onLine (rows n pins) (cols n pins) add d i j then F i j else 0) ≤
        5657300*(m:Int) := by
  obtain ⟨hr,hc,_⟩ := free_axes n pins ok safe
  intro m
  refine Int.le_trans ?_ (SparseOrderPhysical.full_line hr hc (by omega) add d)
  unfold mass
  apply mono
  intro i hi
  apply mono
  intro j hj
  have a := cap i (List.mem_range.mp hi) j (List.mem_range.mp hj)
  unfold allowed at a
  have b := in_box (m:=m) (by omega) (List.mem_range.mp hi) (List.mem_range.mp hj)
  unfold m at b
  dsimp only
  split
  · split at a <;> omega
  · exact Int.le_refl _

#print axioms union
#print axioms unique_charge
#print axioms local_bound
#print axioms global_bound
#print axioms trim
#print axioms diagonal_cut
#print axioms legal_iff
#print axioms pin_cut
#print axioms network_cut
#print axioms residual_axis
#print axioms free_axes
#print axioms board_cut
#print axioms dominated_line

end Queens.SparseOrderDelete
