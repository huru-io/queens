import Std

namespace Queens.TorusBox15

def clip (M w : Int) := max 0 (min M (M+w))

theorem projected {M x : Int} (w : Int) (lo : 0 ≤ x) (hi : x ≤ M) :
    let u := clip M w
    0 ≤ u ∧ u ≤ M ∧ 0 ≤ (M+w-u)*(u-x) := by
  dsimp
  unfold clip
  refine ⟨by omega,by omega,?_⟩
  by_cases low : M+w ≤ 0
  · rw [show max 0 (min M (M+w)) = 0 by omega]
    exact Int.mul_nonneg_of_nonpos_of_nonpos (by omega) (by omega)
  by_cases high : M ≤ M+w
  · rw [show max 0 (min M (M+w)) = M by omega]
    exact Int.mul_nonneg (by omega) (by omega)
  rw [show max 0 (min M (M+w)) = M+w by omega]
  simp

theorem cell {M x : Int} (w : Int) (lo : 0 ≤ x) (hi : x ≤ M) :
    let u := clip M w
    M*x - 2*M*u + u*u ≤ w*(u-x) := by
  obtain ⟨pos,_,h⟩ := projected w lo hi
  have hx := Int.mul_le_mul_of_nonneg_left hi pos
  let u := clip M w
  have eq : w*(u-x) = M*x - 2*M*u + u*u + (M+w-u)*(u-x) + (u*M-u*x) := by grind
  change M*x - 2*M*u + u*u ≤ w*(u-x)
  rw [eq]
  unfold u
  omega

variable {X Y : Type} {M N : Int}

def total (s : List X) (x : X → Int) := (s.map x).sum
def dot (s : List X) (x y : X → Int) := total s (fun i => x i * y i)
def norm (s : List X) (x : X → Int) := dot s x x
def box (M : Int) (w : X → Int) (i : X) := clip M (w i)

theorem summed (s : List X) (x w : X → Int)
    (ok : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ M) :
    let u := box M w
    M*total s x - 2*M*total s u + norm s u ≤ dot s w (fun i => u i - x i) := by
  dsimp only
  induction s with
  | nil => simp [norm,dot,total]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp ok
    have c := cell (w a) ha.1 ha.2
    specialize ih hs
    simp only [norm,dot,total,List.map_cons,List.sum_cons,Int.mul_add,box] at *
    omega

private theorem update (l : List Y) (z y r : Y → Int)
    (step : ∀ j ∈ l, N*y j = N*z j - r j) :
    N*N*norm l y = N*N*norm l z - 2*N*dot l z r + norm l r := by
  induction l with
  | nil => simp [norm,dot,total]
  | cons a l ih =>
    obtain ⟨h,t⟩ := List.forall_mem_cons.mp step
    specialize ih t
    have c : N*N*(y a*y a) = N*N*(z a*z a) - 2*N*(z a*r a) + r a*r a := by grind
    simp only [norm,dot,total,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

/-- Conditions to be supplied separately from incidence geometry, centering
and an exactly balanced comparator. All vectors use one common grid. -/
structure Round (s : List X) (l : List Y) (M N : Int) (x w : X → Int)
    (z y r : Y → Int) : Prop where
  advance : ∀ j ∈ l, N*y j = N*z j - r j
  dual : dot l z r = dot s w (fun i => box M w i - x i)
  spectral : norm l r ≤ N*norm s (box M w)

theorem potential (s : List X) (l : List Y) (x w : X → Int) (z y r : Y → Int)
    (pos : 0 < N) (ok : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ M) (h : Round s l M N x w z y r) :
    N*norm l y + 2*M*total s x + norm s (box M w) ≤
      N*norm l z + 4*M*total s (box M w) := by
  have e := update l z y r h.advance
  have sp := h.spectral
  have d := summed s x w ok
  dsimp only at d
  rw [← h.dual] at d
  have le : N*norm l y ≤ N*norm l z - 2*dot l z r + norm s (box M w) := by
    apply Int.le_of_mul_le_mul_left _ pos
    rw [Int.mul_add,Int.mul_sub,← Int.mul_assoc,← Int.mul_assoc,← Int.mul_assoc N 2,
        Int.mul_comm N 2]
    omega
  rw [Int.mul_assoc 2,Int.mul_assoc 4]
  rw [Int.mul_assoc 2] at d
  omega

def accum (f : Nat → Int) : Nat → Int
  | 0 => 0
  | t+1 => accum f t + f t

theorem telescope (s : List X) (l : List Y) (x : X → Int)
    (w : Nat → X → Int) (z r : Nat → Y → Int) (pos : 0 < N)
    (ok : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ M) (T : Nat)
    (run : ∀ t, t < T → Round s l M N x (w t) (z t) (z (t+1)) (r t)) :
    N*norm l (z T) + T*(2*M*total s x) +
        accum (fun t => norm s (box M (w t))) T ≤
      N*norm l (z 0) + 4*M*accum (fun t => total s (box M (w t))) T := by
  induction T with
  | zero => simp [accum]
  | succ t ih =>
    specialize ih (fun i hi => run i (by omega))
    have h := potential s l x _ _ _ _ pos ok (run t (by omega))
    rw [accum,accum,Int.natCast_succ,Int.add_mul,Int.one_mul,Int.mul_add]
    omega

private theorem norm_nn (s : List X) (x : X → Int) : 0 ≤ norm s x := by
  induction s with
  | nil => exact Int.le_refl _
  | cons i s ih =>
    have p : 0 ≤ x i*x i := by simpa [Int.pow_succ] using Int.sq_nonneg (x i)
    exact Int.add_nonneg p ih

theorem mass (s : List X) (l : List Y) (x : X → Int)
    (w : Nat → X → Int) (z r : Nat → Y → Int) (pos : 0 < N) (cap : 0 < M)
    (ok : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ M) (T : Nat)
    (init : norm l (z 0) = 0)
    (run : ∀ t, t < T → Round s l M N x (w t) (z t) (z (t+1)) (r t)) :
    T*total s x ≤ 2*accum (fun t => total s (box M (w t))) T := by
  have h := telescope s l x w z r pos ok T run
  have p := Int.mul_nonneg (Int.le_of_lt pos) (norm_nn l (z T))
  have q (k : Nat) : 0 ≤ accum (fun t => norm s (box M (w t))) k := by
    induction k with
    | zero => exact Int.le_refl _
    | succ k ih => exact Int.add_nonneg ih (norm_nn _ _)
  rw [init,Int.mul_zero,Int.zero_add,
    show (T:Int)*(2*M*total s x) = 2*M*(T*total s x) by grind,
    show 4*M = 2*M*2 by omega,Int.mul_assoc (2*M) 2] at h
  specialize q T
  exact Int.le_of_mul_le_mul_left (by omega) (show 0 < 2*M by omega)

#print axioms mass
#print axioms projected
#print axioms cell
#print axioms summed
#print axioms potential
#print axioms telescope

end Queens.TorusBox15
