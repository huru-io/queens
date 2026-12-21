import Queens.Bounds.SparseRefund

namespace Queens.SparseRefundIter

open Queens.SparseRefund
open Queens.SparseOrderCut (mass)
open Queens.SparseDescent (total)

variable {X Y : Type}

/-- Original template, holes, and numerical hypotheses in the initial integer units. -/
structure Board (X Y : Type) where
  xs : List X
  ys : List Y
  H : X → Y → Bool
  w : X → Y → Int
  m : Int
  q : Int
  B : Int
  nx : (xs.length : Int) = m
  ny : (ys.length : Int) = m
  pos : 0 < m
  q0 : 0 ≤ q
  gap : 2*q ≤ m
  nonneg : Nonneg xs ys w
  holes : Sparse xs ys H q
  initial : MaxDeficit xs ys (masked H w) B

structure State (X Y : Type) where
  a : X → Y → Int
  w : X → Y → Int
  t : Int

def line (p : List (X × Y)) (w : X → Y → Int) := total p (fun z => w z.1 z.2)

namespace Board

variable (b : Board X Y)

def seed : State X Y :=
  ⟨masked b.H b.w, fun i j => b.w i j - masked b.H b.w i j, 0⟩

def step (s : State X Y) : State X Y :=
  ⟨lost b.xs b.ys b.H s.a,
   fun i j => b.m*s.w i j + paid b.xs b.ys b.H s.a i j,
   b.m*s.t + mass b.xs b.ys s.a⟩

def run : Nat → State X Y
  | 0 => b.seed
  | n+1 => b.step (run n)

/-- Every output numerator at depth n has extra denominator m^n. -/
structure Valid (s : State X Y) (n : Nat) : Prop where
  missing : Nonneg b.xs b.ys s.a
  available : Nonneg b.xs b.ys s.w
  onHoles : ∀ i j, b.H i j = false → s.a i j = 0
  avoids : ∀ i j, b.H i j = true → s.w i j = 0
  floor : ∀ i ∈ b.xs, ∀ j ∈ b.ys, b.m^n * b.seed.w i j ≤ s.w i j
  inc : 0 ≤ s.t
  rows : ∀ i ∈ b.xs, row b.ys s.w i + row b.ys s.a i = b.m^n * row b.ys b.w i + s.t
  cols : ∀ j ∈ b.ys, col b.xs s.w j + col b.xs s.a j = b.m^n * col b.xs b.w j + s.t
  per : MaxDeficit b.xs b.ys s.a ((2*b.q)^n * b.B)
  loss : mass b.xs b.ys s.a ≤ (2*b.q)^n * mass b.xs b.ys b.seed.a
  target : (b.m-2*b.q)*s.t + mass b.xs b.ys s.a ≤ b.m^n * mass b.xs b.ys b.seed.a
  cell : ∀ i ∈ b.xs, ∀ j ∈ b.ys,
    (b.m-2*b.q)*s.w i j + 2*((2*b.q)^n*b.B) ≤
    b.m^n*((b.m-2*b.q)*b.seed.w i j + 2*b.B)
  diagonal : ∀ p, Matching b.xs b.ys p →
    line p s.w ≤ b.m^n * line p b.seed.w + 2*s.t

theorem init : b.Valid b.seed 0 := by
  obtain ⟨ha,hw,zero,r,c⟩ := start b.w b.H b.nonneg
  refine ⟨ha, hw, ?_, zero, ?_, Int.le_refl _, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i j h
    simp [seed, masked, h]
  · simp
  · simpa [seed] using r
  · simpa [seed] using c
  · simpa [seed] using b.initial
  · simp
  · simp [seed]
  · simp
  · simp [seed]

private theorem advance {s : State X Y} {n : Nat} (v : b.Valid s n) :
    b.Valid (b.step s) (n+1) := by
  obtain ⟨loss0,paid0,support,hole⟩ := Queens.SparseRefund.split v.missing b.H
  have m0 : 0 ≤ b.m := Int.le_of_lt b.pos
  have mass0 := Queens.SparseOrderCut.nonneg b.xs b.ys s.a v.missing
  have axes := balance s.w b.H s.t
    (fun i => b.m^n * row b.ys b.w i) (fun j => b.m^n * col b.xs b.w j)
    b.nx b.ny v.rows v.cols
  refine ⟨loss0, ?_, support, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_, ?_⟩
  · intro i hi j hj
    exact Int.add_nonneg (Int.mul_nonneg m0 (v.available i hi j hj)) (paid0 i hi j hj)
  · intro i j h
    simp [step, v.avoids i j h, hole i j h]
  · intro i hi j hj
    have lo := Int.mul_le_mul_of_nonneg_left (v.floor i hi j hj) m0
    have pay := paid0 i hi j hj
    simp only [step, Int.pow_succ', Int.mul_assoc]
    omega
  · exact Int.add_nonneg (Int.mul_nonneg m0 v.inc) mass0
  · intro i hi
    rw [Int.pow_succ', Int.mul_assoc]
    exact axes.1 i hi
  · intro j hj
    rw [Int.pow_succ', Int.mul_assoc]
    exact axes.2 j hj
  · rw [Int.pow_succ', Int.mul_assoc]
    exact max_contraction v.missing b.holes v.per
  · rw [Int.pow_succ', Int.mul_assoc]
    exact Int.le_trans (contraction v.missing b.holes)
      (Int.mul_le_mul_of_nonneg_left v.loss (by have := b.q0; omega))
  · rw [Int.pow_succ', Int.mul_assoc]
    exact Int.le_trans (target_budget v.missing b.holes b.m s.t)
      (Int.mul_le_mul_of_nonneg_left v.target m0)
  · intro i hi j hj
    simp only [Int.pow_succ', Int.mul_assoc (2*b.q) ((2*b.q)^n),
      Int.mul_assoc b.m (b.m^n)]
    exact Int.le_trans (cell_budget v.per b.H s.w v.missing b.gap hi hj)
      (Int.mul_le_mul_of_nonneg_left (v.cell i hi j hj) m0)
  · intro p hp
    have old := Int.mul_le_mul_of_nonneg_left (v.diagonal p hp) m0
    have gain := matching_budget v.missing hp b.H s.w b.m s.t
    simp only [line, step, Int.pow_succ'] at old ⊢
    grind

theorem invariant (n : Nat) : b.Valid (b.run n) n := by
  induction n with
  | zero => exact b.init
  | succ _ ih => exact b.advance ih

/-- A concrete logarithmic iteration count, with zero rounds at side one. -/
def rounds : Nat := if b.m ≤ 1 then 0 else (b.m.toNat - 1).log2 + 1

theorem rounds_bound : b.m ≤ (2 : Int)^b.rounds := by
  unfold rounds
  split
  · simp_all
  · have n : b.m.toNat - 1 ≠ 0 := by omega
    have h := (Nat.log2_lt n).mp (Nat.lt_succ_self _)
    have h' : b.m.toNat ≤ 2^((b.m.toNat-1).log2+1) := by omega
    have cast := Int.ofNat_le.mpr h'
    rw [Int.natCast_pow, Int.toNat_of_nonneg (Int.le_of_lt b.pos)] at cast
    exact cast

private theorem monotone_power {u v : Int} (a : 0 ≤ u) (h : u ≤ v) (n : Nat) :
    u^n ≤ v^n := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Int.pow_succ, Int.pow_succ]
    exact Int.le_trans (Int.mul_le_mul_of_nonneg_right ih a)
      (Int.mul_le_mul_of_nonneg_left h (Int.pow_nonneg (by omega)))

theorem dyadic (small : 4*b.q ≤ b.m) (n : Nat) (long : b.m ≤ (2 : Int)^n) :
    b.m * (2*b.q)^n ≤ b.m^n := by
  have q := b.q0
  have k := monotone_power (u:=2*(2*b.q)) (v:=b.m) (by omega) (by omega) n
  rw [Int.mul_pow] at k
  exact Int.le_trans (Int.mul_le_mul_of_nonneg_right long (Int.pow_nonneg (by omega))) k

/-- The total lost mass at this depth is at most 1/m of the initial loss in real units. -/
theorem total_residual (small : 4*b.q ≤ b.m) (n : Nat) (long : b.m ≤ (2 : Int)^n) :
    b.m * mass b.xs b.ys (b.run n).a ≤ b.m^n * mass b.xs b.ys b.seed.a := by
  have h := Int.mul_le_mul_of_nonneg_left (b.invariant n).loss (Int.le_of_lt b.pos)
  rw [←Int.mul_assoc] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right (b.dyadic small n long)
    (Queens.SparseOrderCut.nonneg _ _ _ b.init.missing))

/-- If the initial worst axis misses at most m*U, all axes now miss at most U. -/
theorem residual (small : 4*b.q ≤ b.m) (n : Nat) (long : b.m ≤ (2 : Int)^n)
    {U : Int} (pos : 0 ≤ U) (initial : b.B ≤ b.m*U) :
    MaxDeficit b.xs b.ys (b.run n).a (b.m^n*U) := by
  have q := b.q0
  have h := Int.mul_le_mul_of_nonneg_left initial
    (Int.pow_nonneg (m:=n) (show 0 ≤ 2*b.q by omega))
  rw [←Int.mul_assoc, Int.mul_comm ((2*b.q)^n) b.m] at h
  have cap := Int.le_trans h (Int.mul_le_mul_of_nonneg_right (b.dyadic small n long) pos)
  have p := (b.invariant n).per
  exact ⟨fun i hi => Int.le_trans (p.1 i hi) cap, fun j hj => Int.le_trans (p.2 j hj) cap⟩

theorem log_residual (small : 4*b.q ≤ b.m) {U : Int} (pos : 0 ≤ U) (initial : b.B ≤ b.m*U) :
    MaxDeficit b.xs b.ys (b.run b.rounds).a (b.m^b.rounds*U) :=
  b.residual small _ b.rounds_bound pos initial

/-- The refunded degree is between its original value plus t and that value minus U,
    after returning to the initial units. -/
theorem log_axes (small : 4*b.q ≤ b.m) {U : Int} (pos : 0 ≤ U) (initial : b.B ≤ b.m*U) :
    let s := b.run b.rounds
    let D := b.m^b.rounds
    (∀ i ∈ b.xs, D * (row b.ys b.w i - U) + s.t ≤ row b.ys s.w i ∧
      row b.ys s.w i ≤ D * row b.ys b.w i + s.t) ∧
    (∀ j ∈ b.ys, D * (col b.xs b.w j - U) + s.t ≤ col b.xs s.w j ∧
      col b.xs s.w j ≤ D * col b.xs b.w j + s.t) := by
  have v := b.invariant b.rounds
  have h := b.log_residual small pos initial
  dsimp only
  constructor
  · intro i hi
    have e := v.rows i hi
    have lo := v.missing.axes.1 i hi
    have up := h.1 i hi
    rw [Int.mul_sub]
    omega
  · intro j hj
    have e := v.cols j hj
    have lo := v.missing.axes.2 j hj
    have up := h.2 j hj
    rw [Int.mul_sub]
    omega

private theorem axis_cap {zs : List X} {f : X → Int} {mask : X → Bool} {q U : Int}
    (nonneg : 0 ≤ U) (box : ∀ i ∈ zs, f i ≤ U) (count : ((zs.filter mask).length : Int) ≤ q) :
    total zs (fun i => if mask i then f i else 0) ≤ q*U := by
  have eq : total zs (fun i => if mask i then f i else 0) = total (zs.filter mask) f := by
    clear box count
    induction zs with
    | nil => rfl
    | cons i zs ih =>
      unfold total at *
      cases h : mask i <;> simp [h, ih]
  rw [eq]
  have h := Queens.SparseDescent.mono (zs.filter mask) f (fun _ => U)
    (fun i hi => box i (List.mem_filter.mp hi).1)
  rw [Queens.SparseDescent.constant] at h
  exact Int.le_trans h (Int.mul_le_mul_of_nonneg_right count nonneg)

/-- The conventional initial deficit cap follows from entry bounds and mask counts. -/
theorem masked_cap {xs : List X} {ys : List Y} {w : X → Y → Int} {H : X → Y → Bool}
    {q U : Int} (holes : Sparse xs ys H q) (nonneg : 0 ≤ U)
    (box : ∀ i ∈ xs, ∀ j ∈ ys, w i j ≤ U) :
    MaxDeficit xs ys (masked H w) (q*U) :=
  ⟨fun i hi => axis_cap nonneg (box i hi) (holes.1 i hi),
   fun j hj => axis_cap nonneg (fun i hi => box i hi j hj) (holes.2 j hj)⟩

#print axioms invariant
#print axioms dyadic
#print axioms total_residual
#print axioms log_residual
#print axioms log_axes
#print axioms masked_cap

end Board
end Queens.SparseRefundIter
