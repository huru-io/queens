import Std

namespace Queens.TorusGram15

variable {X : Type} {s : List X} {B : X → X → Int} {m g D : Int}

def dot (s : List X) (b x : X → Int) := (s.map (fun j => b j * x j)).sum
def mass (s : List X) (b : X → Int) := (s.map b).sum
def act (s : List X) (B : X → X → Int) (x : X → Int) (i : X) := dot s (B i) x

structure Gap (s : List X) (B : X → X → Int) (m g : Int) : Prop where
  pos : 0 < g
  size : g ≤ m
  nn : ∀ i ∈ s, ∀ j ∈ s, 0 ≤ B i j
  bound : ∀ i ∈ s, mass s (B i) ≤ m - g

private theorem mono (s : List X) (b x y : X → Int)
    (nn : ∀ i ∈ s, 0 ≤ b i) (le : ∀ i ∈ s, x i ≤ y i) :
    dot s b x ≤ dot s b y := by
  induction s with
  | nil => exact Int.le_refl _
  | cons a s ih =>
    simp only [List.forall_mem_cons] at nn le
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_left le.1 nn.1) (ih nn.2 le.2)

private theorem affine (s : List X) (b x y : X → Int) (u v w : Int) :
    dot s b (fun i => u + v*x i + w*y i) =
    u*mass s b + v*dot s b x + w*dot s b y := by
  induction s with
  | nil => simp [dot,mass]
  | cons a s ih =>
    simp only [dot,mass,List.map_cons,List.sum_cons] at *
    grind

private theorem const (s : List X) (b : X → Int) (u : Int) :
    dot s b (fun _ => u) = u * mass s b := by
  simpa using affine s b b b u 0 0

private theorem upper (v : Gap s B m g) (x : X → Int) (h : 0 ≤ D)
    (le : ∀ j ∈ s, x j ≤ D) (i : X) (hi : i ∈ s) :
    act s B x i ≤ (m-g)*D := by
  have a := mono s (B i) x (fun _ => D) (v.nn i hi) le
  rw [const,Int.mul_comm] at a
  exact Int.le_trans a (Int.mul_le_mul_of_nonneg_right (v.bound i hi) h)

private theorem maxAt (x : X → Int) (i : X) (hi : i ∈ s) :
    ∃ j ∈ s, ∀ k ∈ s, x k ≤ x j := by
  induction s generalizing i with
  | nil => simp at hi
  | cons j s ih =>
    by_cases h : ∀ k ∈ s, x k ≤ x j
    · exact ⟨j,by simp,List.forall_mem_cons.mpr ⟨Int.le_refl _,h⟩⟩
    · obtain ⟨k,hk,e⟩ : ∃ k ∈ s, x j < x k := by
        apply Classical.byContradiction
        intro no
        exact h (fun k hk => Int.le_of_not_gt (fun a => no ⟨k,hk,a⟩))
      obtain ⟨a,ha,le⟩ := ih k hk
      exact ⟨a,List.mem_cons_of_mem _ ha,List.forall_mem_cons.mpr
        ⟨Int.le_trans (Int.le_of_lt e) (le k hk),le⟩⟩

theorem maximum (v : Gap s B m g) (x : X → Int)
    (sub : ∀ j ∈ s, m*x j ≤ act s B x j) (i : X) (hi : i ∈ s) : x i ≤ 0 := by
  obtain ⟨j,hj,h⟩ := maxAt x i hi
  apply Int.le_trans (h i hi)
  apply Int.le_of_not_gt
  intro hpos
  have le := Int.le_trans (sub j hj) (upper v x (Int.le_of_lt hpos) h j hj)
  rw [Int.sub_mul] at le
  have := Int.mul_pos v.pos hpos
  omega

/-- Numerators x, common positive denominator D. -/
def Solves (s : List X) (B : X → X → Int) (m D : Int) (x : X → Int) :=
  ∀ i ∈ s, m*x i = D + act s B x i

def Box (s : List X) (m g D : Int) (x : X → Int) :=
  ∀ i ∈ s, D ≤ m*x i ∧ g*x i ≤ D

theorem bounds (v : Gap s B m g) (hd : 0 < D) {x : X → Int}
    (ok : Solves s B m D x) : Box s m g D x := by
  have nonneg (i : X) (hi : i ∈ s) : 0 ≤ x i := by
    have h := maximum v (fun j => 0 + (-1)*x j + 0*x j) (by
      intro j hj
      have e := ok j hj
      unfold act at *
      rw [affine]
      grind) i hi
    simpa using h
  intro i hi
  constructor
  · have h := mono s (B i) (fun _ => 0) x (v.nn i hi) nonneg
    rw [const,Int.zero_mul] at h
    rw [ok i hi]
    exact Int.le_add_of_nonneg_right h
  · have h := maximum v (fun j => (-D) + g*x j + 0*x j) (by
      intro j hj
      have e := ok j hj
      have b := Int.mul_le_mul_of_nonneg_left (v.bound j hj) (Int.le_of_lt hd)
      unfold act at *
      rw [affine]
      rw [Int.mul_sub] at b
      simp only [Int.zero_mul,Int.add_zero,Int.mul_add,Int.mul_neg,Int.neg_mul,Int.mul_comm m D,
        show m*(g*x j) = g*(m*x j) by grind,e]
      rw [Int.mul_comm g D]
      omega) i hi
    omega

def residual (s : List X) (B : X → X → Int) (m D : Int) (x : X → Int) (i : X) :=
  D + act s B x i - m*x i

def step (s : List X) (B : X → X → Int) (D : Int) (x : X → Int) (i : X) :=
  D + act s B x i

theorem step_identity (s : List X) (B : X → X → Int) (m D : Int) (x : X → Int) (i : X) :
    residual s B m (m*D) (step s B D x) i = act s B (residual s B m D x) i := by
  have a : step s B D x = fun j => D + 1 * act s B x j + 0*x j := by
    funext j; simp [step]
  have b : residual s B m D x = fun j => D + 1 * act s B x j + (-m)*x j := by
    funext j; simp [residual,Int.neg_mul]; omega
  rw [b,residual,a,act,affine,act,affine]
  unfold act
  grind

theorem contract (v : Gap s B m g) (x : X → Int) {R : Int} (hr : 0 ≤ R)
    (h : ∀ j ∈ s, 0 ≤ residual s B m D x j ∧ residual s B m D x j ≤ R)
    (i : X) (hi : i ∈ s) :
    0 ≤ residual s B m (m*D) (step s B D x) i ∧
    residual s B m (m*D) (step s B D x) i ≤ (m-g)*R := by
  rw [step_identity]
  have le := mono s (B i) (fun _ => 0) (residual s B m D x) (v.nn i hi)
    (fun j hj => (h j hj).1)
  rw [const,Int.zero_mul] at le
  exact ⟨le,upper v _ hr (fun j hj => (h j hj).2) i hi⟩

theorem preserve (v : Gap s B m g) (x : X → Int) (hd : 0 < D)
    (h : ∀ j ∈ s, 0 ≤ x j ∧ g*x j ≤ D) : Box s m g (m*D) (step s B D x) := by
  intro i hi
  have le := mono s (B i) (fun _ => 0) x (v.nn i hi) (fun j hj => (h j hj).1)
  rw [const,Int.zero_mul] at le
  have pos := v.pos
  have size := v.size
  constructor
  · exact Int.mul_le_mul_of_nonneg_left (Int.le_add_of_nonneg_right le) (by omega)
  · have z := upper v (fun j => 0 + g*x j + 0*x j) (Int.le_of_lt hd)
      (by intro j hj; simpa using (h j hj).2) i hi
    unfold act at z
    rw [affine,Int.sub_mul] at z
    unfold step act
    rw [Int.mul_add]
    simp at z
    omega

def iterate (s : List X) (B : X → X → Int) (m : Int) : Nat → X → Int
  | 0 => fun _ => 0
  | t+1 => step s B (m^t) (iterate s B m t)

theorem finite (v : Gap s B m g) (t : Nat) :
    (∀ i ∈ s, 0 ≤ residual s B m (m^t) (iterate s B m t) i ∧
      residual s B m (m^t) (iterate s B m t) i ≤ (m-g)^t) ∧
    Box s m g (m^(t+1)) (iterate s B m (t+1)) := by
  have hm := Int.lt_of_lt_of_le v.pos v.size
  have hg := Int.sub_nonneg_of_le v.size
  induction t with
  | zero =>
    constructor
    · intro i hi
      simp [iterate,residual,act,const]
    · rw [iterate,Int.pow_succ']
      apply preserve v _ (by simp)
      intro i hi
      simp [iterate]
  | succ t ih =>
    constructor
    · rw [iterate,Int.pow_succ',Int.pow_succ']
      exact contract v _ (Int.pow_nonneg hg) ih.1
    · rw [iterate,Int.pow_succ']
      apply preserve v _ (Int.pow_pos hm)
      intro i hi
      have b := ih.2 i hi
      have p : 0 < m^(t+1) := Int.pow_pos hm
      refine ⟨?_,b.2⟩
      exact Int.le_of_mul_le_mul_left (by rw [Int.mul_zero]; omega) hm

private theorem addRows (s : List X) (b c x : X → Int) (u v : Int) :
    dot s (fun j => u*b j + v*c j) x = u*dot s b x + v*dot s c x := by
  induction s with
  | nil => simp [dot]
  | cons a s ih =>
    simp only [dot,List.map_cons,List.sum_cons] at *
    grind

private theorem addMass (s : List X) (b c : X → Int) (u v : Int) :
    mass s (fun j => u*b j + v*c j) = u*mass s b + v*mass s c := by
  simpa [mass,dot] using addRows s b c (fun _ => 1) u v

private theorem mass_nonneg (s : List X) (b : X → Int) (h : ∀ i ∈ s, 0 ≤ b i) :
    0 ≤ mass s b := by
  induction s with
  | nil => exact Int.le_refl _
  | cons a s ih =>
    obtain ⟨ha,rest⟩ := List.forall_mem_cons.mp h
    exact Int.add_nonneg ha (ih rest)

private def reduced (B : X → X → Int) (a : X) (p : Int) (i j : X) :=
  p*B i j + B i a*B a j

private theorem pivot {a : X} (v : Gap (a::s) B m g) : 0 < m-B a a := by
  have h := v.bound a (by simp)
  change B a a + mass s (B a) ≤ m-g at h
  have z := mass_nonneg s (B a) (fun j hj => v.nn a (by simp) j (by simp [hj]))
  have := v.pos
  omega

private theorem eliminate {a : X} (v : Gap (a::s) B m g) :
    Gap s (reduced B a (m-B a a)) ((m-B a a)*m) ((m-B a a)*g) := by
  let p := m-B a a
  have pos : 0 < p := pivot v
  have nn := Int.le_of_lt pos
  refine ⟨Int.mul_pos pos v.pos,Int.mul_le_mul_of_nonneg_left v.size nn,?_,?_⟩
  · intro i hi j hj
    exact Int.add_nonneg (Int.mul_nonneg nn (v.nn i (by simp [hi]) j (by simp [hj])))
      (Int.mul_nonneg (v.nn i (by simp [hi]) a (by simp)) (v.nn a (by simp) j (by simp [hj])))
  · intro i hi
    have hi' := v.bound i (by simp [hi])
    have ha := v.bound a (by simp)
    change B i a + mass s (B i) ≤ m-g at hi'
    change B a a + mass s (B a) ≤ m-g at ha
    have e := Int.mul_le_mul_of_nonneg_left hi' nn
    have z := v.pos
    have f := Int.mul_le_mul_of_nonneg_left (show mass s (B a) ≤ p by unfold p; omega)
      (v.nn i (by simp [hi]) a (by simp))
    change mass s (fun j => p*B i j + B i a*B a j) ≤ p*m-p*g
    rw [addMass]
    rw [Int.mul_add,Int.mul_sub] at e
    rw [Int.mul_comm (B i a) p] at f
    omega

private theorem backsub (s : List X) (b x y : X → Int) (p : Int)
    (h : ∀ j ∈ s, y j = p*x j) :
    dot s b y = p*dot s b x := by
  induction s with
  | nil => simp [dot]
  | cons a s ih =>
    obtain ⟨ha,hs⟩ := List.forall_mem_cons.mp h
    specialize ih hs
    simp only [dot,List.map_cons,List.sum_cons] at *
    grind

/-- Fraction-free elimination on an arbitrary integer right-hand side. -/
theorem solve (v : Gap s B m g) (nd : s.Nodup) (f : X → Int) :
    ∃ (D : Int) (x : X → Int), 0 < D ∧
      ∀ i ∈ s, m*x i = D*f i + act s B x i := by
  classical
  induction s generalizing B m g f with
  | nil => exact ⟨1,f,by decide,by simp⟩
  | cons a s ih =>
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp nd
    let p := m - B a a
    have pos : 0 < p := pivot v
    obtain ⟨D,x,hd,hx⟩ := ih (eliminate v) rest (fun i => p*f i + B i a*f a)
    let y := fun i => if i = a then D*f a + dot s (B a) x else p*x i
    have tail (i : X) (hi : i ∈ s) : y i = p*x i := by
      have ne : i ≠ a := fun e => absent (e ▸ hi)
      simp [y,ne]
    have head : y a = D*f a + dot s (B a) x := by simp [y]
    refine ⟨p*D,y,Int.mul_pos pos hd,?_⟩
    intro i hi
    change m*y i = p*D*f i + (B i a*y a + dot s (B i) y)
    rw [backsub s (B i) x y p tail,head]
    rcases List.mem_cons.mp hi with e | hi
    · subst i
      rw [head]
      unfold p
      grind
    · rw [tail i hi]
      specialize hx i hi
      change p*m*x i = D*(p*f i + B i a*f a) +
        dot s (fun j => p*B i j + B i a*B a j) x at hx
      rw [addRows] at hx
      grind

theorem exists_box (v : Gap s B m g) (nd : s.Nodup) :
    ∃ (D : Int) (x : X → Int), 0 < D ∧ Solves s B m D x ∧ Box s m g D x := by
  obtain ⟨D,x,hd,ok⟩ := solve v nd (fun _ => 1)
  have sol : Solves s B m D x := by simpa [Solves] using ok
  exact ⟨D,x,hd,sol,bounds v hd sol⟩

private theorem compare (v : Gap s B m g) {E : Int} {x y : X → Int}
    (hx : Solves s B m D x) (hy : Solves s B m E y) (i : X) (hi : i ∈ s) :
    E*x i ≤ D*y i := by
  have h := maximum v (fun j => 0 + E*x j + (-D)*y j) (by
    intro j hj
    specialize hx j hj
    specialize hy j hj
    unfold act at *
    rw [affine]
    apply Int.le_of_eq
    grind) i hi
  rw [Int.neg_mul] at h
  omega

theorem unique (v : Gap s B m g) {E : Int} {x y : X → Int}
    (hx : Solves s B m D x) (hy : Solves s B m E y) (i : X) (hi : i ∈ s) :
    E*x i = D*y i :=
  Int.le_antisymm (compare v hx hy i hi) (compare v hy hx i hi)

section
variable [DecidableEq X]

def complement (m : Int) (A : X → X → Int) (i j : X) :=
  (if i = j then m else 0) - A i j

private theorem complement_dot (nd : s.Nodup) (i : X) (A : X → X → Int) (x : X → Int) :
    dot s (complement m A i) x =
      (if i ∈ s then m*x i else 0) - dot s (A i) x := by
  induction s with
  | nil => simp [dot]
  | cons a s ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    specialize ih tail
    change complement m A i a*x a + dot s (complement m A i) x = _
    rw [ih]
    change _ = _ - (A i a*x a + dot s (A i) x)
    unfold complement
    by_cases e : i = a
    · subst i
      simp [absent,Int.sub_mul]
      omega
    · simp [e,Int.neg_mul]
      omega

/-- Input form used in the torus note. Symmetry is unnecessary. -/
theorem matrix (nd : s.Nodup) (A : X → X → Int) (pos : 0 < g) (size : g ≤ m)
    (diag : ∀ i ∈ s, A i i ≤ m)
    (off : ∀ i ∈ s, ∀ j ∈ s, i ≠ j → A i j ≤ 0)
    (rows : ∀ i ∈ s, g ≤ mass s (A i)) :
    ∃ (D : Int) (x : X → Int), 0 < D ∧
      (∀ i ∈ s, dot s (A i) x = D) ∧ Box s m g D x ∧
      ∀ (E : Int) (y : X → Int), (∀ i ∈ s, dot s (A i) y = E) →
        ∀ i ∈ s, E*x i = D*y i := by
  have v : Gap s (complement m A) m g := by
    refine ⟨pos,size,?_,?_⟩
    · intro i hi j hj
      unfold complement
      split
      · subst j; exact Int.sub_nonneg_of_le (diag i hi)
      · exact Int.sub_nonneg_of_le (off i hi j hj (by assumption))
    · intro i hi
      have e := complement_dot (m:=m) nd i A (fun _ => 1)
      simp [hi,dot] at e
      change mass s (complement m A i) = m - mass s (A i) at e
      have h := rows i hi
      unfold mass at *
      omega
  obtain ⟨D,x,hd,hx,b⟩ := exists_box v nd
  refine ⟨D,x,hd,?_,b,?_⟩
  · intro i hi
    specialize hx i hi
    rw [act,complement_dot nd,ite_eq_left hi] at hx
    omega
  · intro E y hy
    apply unique v hx
    intro i hi
    rw [act,complement_dot nd,ite_eq_left hi,hy i hi]
    omega
end

theorem arithmetic (n k h m L g d : Int) (pins : 0 ≤ k) (pad : 0 ≤ h)
    (side : m = n-k) (len : L = m+h) (gap : g = n-9*k-5*h) :
    g ≤ m ∧ (m-2*k ≤ d → g ≤ 4*d - (m+2*L)) ∧
    (m-2*k-h ≤ d → g ≤ 4*d - (2*m+L)) := by omega

#print axioms maximum
#print axioms bounds
#print axioms step_identity
#print axioms contract
#print axioms preserve
#print axioms finite
#print axioms solve
#print axioms exists_box
#print axioms unique
#print axioms matrix
#print axioms arithmetic
end Queens.TorusGram15
