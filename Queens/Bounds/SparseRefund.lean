import Queens.Bounds.SparseOrderCut

namespace Queens.SparseRefund

open Queens.SparseDescent (total mono plus minus constant swap scale)
open Queens.SparseOrderCut (mass append)

variable {X Y : Type}

def row (ys : List Y) (a : X → Y → Int) (i : X) := total ys (a i)
def col (xs : List X) (a : X → Y → Int) (j : Y) := total xs (fun i => a i j)

def Nonneg (xs : List X) (ys : List Y) (a : X → Y → Int) :=
  ∀ i ∈ xs, ∀ j ∈ ys, 0 ≤ a i j

def MaxDeficit (xs : List X) (ys : List Y) (a : X → Y → Int) (B : Int) :=
  (∀ i ∈ xs, row ys a i ≤ B) ∧ (∀ j ∈ ys, col xs a j ≤ B)

/-- H is true on missing cells. -/
def Sparse (xs : List X) (ys : List Y) (H : X → Y → Bool) (q : Int) :=
  (∀ i ∈ xs, ((ys.filter (H i)).length : Int) ≤ q) ∧
  (∀ j ∈ ys, ((xs.filter fun i => H i j).length : Int) ≤ q)

/-- All additions and new losses are numerators with extra denominator m. -/
def proposal (xs : List X) (ys : List Y) (a : X → Y → Int) (i : X) (j : Y) :=
  row ys a i + col xs a j

def masked (H : X → Y → Bool) (f : X → Y → Int) (i : X) (j : Y) :=
  if H i j then f i j else 0

def lost (xs : List X) (ys : List Y) (H : X → Y → Bool) (a : X → Y → Int) :=
  masked H (proposal xs ys a)

def paid (xs : List X) (ys : List Y) (H : X → Y → Bool) (a : X → Y → Int) (i : X) (j : Y) :=
  proposal xs ys a i j - lost xs ys H a i j

variable {xs : List X} {ys : List Y} {a : X → Y → Int} {H : X → Y → Bool} {q B m : Int}

private theorem positive {zs : List X} {f : X → Int} (h : ∀ i ∈ zs, 0 ≤ f i) :
    0 ≤ total zs f := by
  simpa [constant] using mono zs (fun _ => 0) f h

theorem Nonneg.axes (ha : Nonneg xs ys a) :
    (∀ i ∈ xs, 0 ≤ row ys a i) ∧ (∀ j ∈ ys, 0 ≤ col xs a j) :=
  ⟨fun i hi => positive (ha i hi), fun j hj => positive (fun i hi => ha i hi j hj)⟩

theorem Nonneg.proposed (ha : Nonneg xs ys a) : Nonneg xs ys (proposal xs ys a) :=
  fun i hi j hj => Int.add_nonneg (ha.axes.1 i hi) (ha.axes.2 j hj)

theorem split (ha : Nonneg xs ys a) (H : X → Y → Bool) :
    Nonneg xs ys (lost xs ys H a) ∧ Nonneg xs ys (paid xs ys H a) ∧
    (∀ i j, H i j = false → lost xs ys H a i j = 0) ∧
    (∀ i j, H i j = true → paid xs ys H a i j = 0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    have h := ha.proposed i hi j hj
    cases e : H i j <;> simp [lost, masked, e, h]
  · intro i hi j hj
    have h := ha.proposed i hi j hj
    cases e : H i j <;> simp [paid, lost, masked, e, h]
  · intro i j h
    simp [lost, masked, h]
  · intro i j h
    simp [paid, lost, masked, h]

theorem row_gain (xs : List X) (ys : List Y) (a : X → Y → Int) (i : X) :
    row ys (proposal xs ys a) i = ys.length * row ys a i + mass xs ys a := by
  unfold row proposal col mass
  rw [plus, constant, swap]
  rfl

theorem col_gain (xs : List X) (ys : List Y) (a : X → Y → Int) (j : Y) :
    col xs (proposal xs ys a) j = xs.length * col xs a j + mass xs ys a := by
  unfold col proposal row mass
  rw [plus, constant, Int.add_comm]
  rfl

/-- Removing the holes initially gives the balance identities at common increment zero. -/
theorem start (w : X → Y → Int) (H : X → Y → Bool) (hw : Nonneg xs ys w) :
    let a₀ := masked H w
    let w₀ := fun i j => w i j - a₀ i j
    Nonneg xs ys a₀ ∧ Nonneg xs ys w₀ ∧
    (∀ i j, H i j = true → w₀ i j = 0) ∧
    (∀ i ∈ xs, row ys w₀ i + row ys a₀ i = row ys w i + 0) ∧
    (∀ j ∈ ys, col xs w₀ j + col xs a₀ j = col xs w j + 0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    cases e : H i j <;> simp [masked, e, hw i hi j hj]
  · intro i hi j hj
    cases e : H i j <;> simp [masked, e, hw i hi j hj]
  · intro i j h
    simp [masked, h]
  · intro i _
    unfold row
    rw [minus]
    omega
  · intro j _
    unfold col
    rw [minus]
    omega

/-- Each original degree (R or C) gets the same common increment, up to the next losses. -/
theorem balance (w : X → Y → Int) (H : X → Y → Bool) (t : Int) (R : X → Int) (C : Y → Int)
    (nx : (xs.length : Int) = m) (ny : (ys.length : Int) = m)
    (rx : ∀ i ∈ xs, row ys w i + row ys a i = R i + t)
    (cy : ∀ j ∈ ys, col xs w j + col xs a j = C j + t) :
    let next := fun i j => m*w i j + paid xs ys H a i j
    (∀ i ∈ xs, row ys next i + row ys (lost xs ys H a) i = m*R i + (m*t + mass xs ys a)) ∧
    (∀ j ∈ ys, col xs next j + col xs (lost xs ys H a) j = m*C j + (m*t + mass xs ys a)) := by
  dsimp only
  constructor
  · intro i hi
    have g := row_gain xs ys a i
    rw [ny] at g
    rw [←Int.add_assoc, ←Int.mul_add, ←rx i hi, Int.mul_add]
    unfold row paid
    rw [plus, scale, minus]
    unfold row at g
    omega
  · intro j hj
    have g := col_gain xs ys a j
    rw [nx] at g
    rw [←Int.add_assoc, ←Int.mul_add, ←cy j hj, Int.mul_add]
    unfold col paid
    rw [plus, scale, minus]
    unfold col at g
    omega

private theorem filtered (zs : List X) (p : X → Bool) (f : X → Int) :
    total zs (fun i => if p i then f i else 0) = total (zs.filter p) f := by
  induction zs with
  | nil => rfl
  | cons i zs ih =>
    unfold total at *
    cases h : p i <;> simp [h, ih]

private theorem few (zs : List X) (p : X → Bool) (f : X → Int) (h : ∀ i ∈ zs, f i ≤ B)
    (pos : 0 ≤ B) (count : ((zs.filter p).length : Int) ≤ q) :
    total zs (fun i => if p i then f i else 0) ≤ q*B := by
  rw [filtered]
  have u := mono (zs.filter p) f (fun _ => B) (fun i hi => h i (List.mem_filter.mp hi).1)
  rw [constant] at u
  exact Int.le_trans u (Int.mul_le_mul_of_nonneg_right count pos)

/-- A mask of degree at most q captures at most 2q times the old missing mass. -/
theorem contraction (ha : Nonneg xs ys a) (holes : Sparse xs ys H q) :
    mass xs ys (lost xs ys H a) ≤ 2*q*mass xs ys a := by
  let u := masked H (fun i _ => row ys a i)
  let v := masked H (fun _ j => col xs a j)
  have eq : mass xs ys (lost xs ys H a) = mass xs ys u + mass xs ys v := by
    have eq' : lost xs ys H a = fun i j => u i j + v i j := by
      funext i j
      cases h : H i j <;> simp [u, v, lost, masked, proposal, h]
    rw [eq']
    simp only [mass, plus]
  have r : mass xs ys u ≤ q*mass xs ys a := by
    unfold mass
    rw [←scale]
    apply mono
    intro i hi
    exact few ys (H i) (fun _ => row ys a i) (fun _ _ => Int.le_refl _)
      (ha.axes.1 i hi) (holes.1 i hi)
  have c : mass xs ys v ≤ q*mass xs ys a := by
    unfold mass
    rw [swap, swap xs ys a, ←scale]
    apply mono
    intro j hj
    exact few xs (fun i => H i j) (fun _ => col xs a j) (fun _ _ => Int.le_refl _)
      (ha.axes.2 j hj) (holes.2 j hj)
  rw [eq, Int.mul_assoc]
  omega

theorem pointwise (hm : MaxDeficit xs ys a B) :
    ∀ i ∈ xs, ∀ j ∈ ys, proposal xs ys a i j ≤ 2*B := by
  intro i hi j hj
  unfold proposal
  have := hm.1 i hi
  have := hm.2 j hj
  omega

theorem max_contraction (ha : Nonneg xs ys a) (holes : Sparse xs ys H q)
    (hm : MaxDeficit xs ys a B) :
    MaxDeficit xs ys (lost xs ys H a) (2*q*B) := by
  rw [Int.mul_comm 2 q, Int.mul_assoc]
  constructor
  · intro i hi
    have b := hm.1 i hi
    have z := ha.axes.1 i hi
    exact few ys (H i) (proposal xs ys a i) (pointwise hm i hi) (by omega) (holes.1 i hi)
  · intro j hj
    have b := hm.2 j hj
    have z := ha.axes.2 j hj
    exact few xs (fun i => H i j) (fun i => proposal xs ys a i j)
      (fun i hi => pointwise hm i hi j hj) (by omega) (holes.2 j hj)

private theorem subset_total {zs us : List X} {f : X → Int} (nd : zs.Nodup)
    (sub : ∀ i ∈ zs, i ∈ us) (pos : ∀ i ∈ us, 0 ≤ f i) :
    total zs f ≤ total us f := by
  induction zs generalizing us with
  | nil => exact positive pos
  | cons i zs ih =>
    obtain ⟨no,nd⟩ := List.nodup_cons.mp nd
    obtain ⟨l,r,rfl⟩ := List.mem_iff_append.mp (sub i List.mem_cons_self)
    have le : total zs f ≤ total (l ++ r) f := by
      apply ih nd
      · intro j hj
        have h := sub j (List.mem_cons.mpr (.inr hj))
        have n : j ≠ i := by intro e; subst j; exact no hj
        simpa [n] using h
      · intro j hj
        apply pos
        simp at hj ⊢
        exact hj.elim .inl (fun h => .inr (.inr h))
    rw [append] at le ⊢
    change f i + total zs f ≤ total l f + (f i + total r f)
    omega

/-- This list may be any partial matching. Only the two projections must be injective. -/
def Matching (xs : List X) (ys : List Y) (p : List (X × Y)) :=
  (p.map Prod.fst).Nodup ∧ (p.map Prod.snd).Nodup ∧
  (∀ z ∈ p, z.1 ∈ xs ∧ z.2 ∈ ys)

theorem matching (ha : Nonneg xs ys a) {p : List (X × Y)} (hm : Matching xs ys p) :
    total p (fun z => proposal xs ys a z.1 z.2) ≤ 2*mass xs ys a := by
  obtain ⟨r,c,b⟩ := hm
  have R : total (p.map Prod.fst) (row ys a) ≤ mass xs ys a := by
    apply subset_total r _ ha.axes.1
    intro i hi
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hi
    exact (b z hz).1
  have C : total (p.map Prod.snd) (col xs a) ≤ mass xs ys a := by
    unfold mass
    rw [swap]
    apply subset_total c _ ha.axes.2
    intro j hj
    obtain ⟨z,hz,rfl⟩ := List.mem_map.mp hj
    exact (b z hz).2
  unfold proposal
  rw [plus, Int.two_mul]
  simpa only [total, List.map_map, Function.comp_def] using Int.add_le_add R C

theorem paid_matching (ha : Nonneg xs ys a) {p : List (X × Y)} (hm : Matching xs ys p)
    (H : X → Y → Bool) :
    total p (fun z => paid xs ys H a z.1 z.2) ≤ 2*mass xs ys a := by
  refine Int.le_trans ?_ (matching ha hm)
  apply mono
  intro z hz
  obtain ⟨i,j⟩ := hm.2.2 z hz
  have := (split ha H).1 z.1 i z.2 j
  unfold paid
  omega

/-- Charge each increase of the common target against the shrinking missing mass. -/
theorem target_budget (ha : Nonneg xs ys a) (holes : Sparse xs ys H q) (m t : Int) :
    (m-2*q)*(m*t + mass xs ys a) + mass xs ys (lost xs ys H a) ≤
    m*((m-2*q)*t + mass xs ys a) := by
  have := contraction ha holes
  grind

/-- Scale B to 2*q*B by max_contraction. This leaves the same cell budget. -/
theorem cell_budget (hm : MaxDeficit xs ys a B) (H : X → Y → Bool) (w : X → Y → Int)
    (ha : Nonneg xs ys a) (gap : 2*q ≤ m) {i : X} {j : Y} (hi : i ∈ xs) (hj : j ∈ ys) :
    (m-2*q)*(m*w i j + paid xs ys H a i j) + 2*(2*q*B) ≤
    m*((m-2*q)*w i j + 2*B) := by
  have h := pointwise hm i hi j hj
  have z := (split ha H).1 i hi j hj
  have p : paid xs ys H a i j ≤ 2*B := by unfold paid; omega
  have := Int.mul_le_mul_of_nonneg_left p (show 0 ≤ m-2*q by omega)
  grind

/-- The mass on a matching grows by at most twice the gain in target. -/
theorem matching_budget (ha : Nonneg xs ys a) {p : List (X × Y)} (hm : Matching xs ys p)
    (H : X → Y → Bool) (w : X → Y → Int) (m t : Int) :
    m*(2*t - total p (fun z => w z.1 z.2)) ≤
    2*(m*t + mass xs ys a) -
      total p (fun z => m*w z.1 z.2 + paid xs ys H a z.1 z.2) := by
  rw [plus, scale]
  have := paid_matching ha hm H
  grind

#print axioms target_budget
#print axioms cell_budget
#print axioms matching_budget
#print axioms start
#print axioms split
#print axioms row_gain
#print axioms col_gain
#print axioms balance
#print axioms contraction
#print axioms pointwise
#print axioms max_contraction
#print axioms matching
#print axioms paid_matching

end Queens.SparseRefund
