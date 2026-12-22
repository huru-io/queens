import Queens.Bounds.TorusBox15

namespace Queens.TorusBridge16
open TorusBox15

variable {X Y C : Type} [DecidableEq Y] [DecidableEq C]
  {M N : Int} {s full : List X} {l : List Y} {W : Y → X → Int} {c : Y → C}

def load (s : List X) (W : Y → X → Int) (u : X → Int) (j : Y) :=
  dot s (W j) u

def cell (l : List Y) (W : Y → X → Int) (z : Y → Int) (i : X) :=
  dot l z (fun j => W j i)

def Centered (l : List Y) (c : Y → C) (v : Y → Int) : Prop :=
  ∀ a : C → Int, dot l v (fun j => a (c j)) = 0

def Uniform (l : List Y) (c : Y → C) (v : Y → Int) : Prop :=
  ∃ a : C → Int, ∀ j ∈ l, v j = a (c j)

structure Plane (full : List X) (l : List Y) (W : Y → X → Int)
    (c : Y → C) (N : Int) : Prop where
  distinct : l.Nodup
  gram : ∀ j ∈ l, ∀ k ∈ l,
    dot full (W j) (W k) = (if k = j then N else 0) + if c k = c j then 0 else 1

theorem dot_sub (s : List X) (u v w : X → Int) :
    dot s u (fun i => v i - w i) = dot s u v - dot s u w := by
  induction s with
  | nil => simp [dot,total]
  | cons i s ih =>
    simp only [dot,total,List.map_cons,List.sum_cons,Int.mul_sub] at *
    omega

theorem dot_permute (s : List X) (u v : X → Int) :
    dot s u v = dot s v u := by simp [dot,Int.mul_comm]

theorem dot_same (s : List X) (u v w : X → Int)
    (h : ∀ i ∈ s, v i = w i) : dot s u v = dot s u w := by
  unfold dot total
  exact congrArg List.sum (List.map_congr_left (fun i hi => by rw [h i hi]))

omit [DecidableEq Y] [DecidableEq C] in
theorem orth (l : List Y) (c : Y → C) (v f : Y → Int)
    (z : Centered l c v) (u : Uniform l c f) : dot l v f = 0 := by
  obtain ⟨a,h⟩ := u
  exact (dot_same _ _ _ _ h).trans (z a)

omit [DecidableEq Y] in
theorem adjoint (s : List X) (l : List Y) (W : Y → X → Int) (v : Y → Int) (u : X → Int) :
    dot l v (load s W u) = dot s (cell l W v) u := by
  induction l with
  | nil =>
    induction s with
    | nil => simp [dot,total]
    | cons i s ih =>
      simp [load,cell,dot,total] at ih ⊢
      assumption
  | cons j l ih =>
    change v j * dot s (W j) u + dot l v (load s W u) = _
    rw [ih]
    clear ih
    induction s with
    | nil => simp [dot,total]
    | cons i s ih =>
      change v j * (W j i * u i + dot s (W j) u) +
        (cell l W v i * u i + dot s (cell l W v) u) =
        (v j * W j i + cell l W v i) * u i + dot s (cell (j::l) W v) u
      rw [← ih]
      grind

theorem delta (l : List Y) (v : Y → Int) (j : Y) (N : Int)
    (nd : l.Nodup) : dot l v (fun k => if k = j then N else 0) =
      if j ∈ l then v j*N else 0 := by
  induction l with
  | nil => simp [dot,total]
  | cons k l ih =>
    obtain ⟨h,nd⟩ := List.nodup_cons.mp nd
    change v k * (if k = j then N else 0) + dot l v (fun p => if p = j then N else 0) = _
    rw [ih nd]
    by_cases eq : k = j
    · subst k
      simp [h]
    · simp [eq,Ne.symm eq]

theorem eigen (plane : Plane full l W c N) (v : Y → Int) (z : Centered l c v)
    (j : Y) (hj : j ∈ l) : load full W (cell l W v) j = v j*N := by
  unfold load
  rw [dot_permute, ← adjoint]
  let a (b : C) := if b = c j then 0 else (1:Int)
  have h : dot l v (fun k => load full W (W j) k - a (c k)) =
      dot l v (fun k => if k = j then N else 0) := by
    apply dot_same
    intro k hk
    unfold load a
    rw [dot_permute, plane.gram j hj k hk]
    omega
  rw [dot_sub, z a, Int.sub_zero, delta _ _ _ _ plane.distinct, ite_eq_left hj] at h
  exact h

theorem scale (l : List X) (v : X → Int) (N : Int) :
    dot l v (fun j => v j*N) = N * norm l v := by
  induction l with
  | nil => simp [norm,dot,total]
  | cons i l ih =>
    change v i * (v i*N) + dot l v (fun j => v j*N) =
      N * (v i * v i + norm l v)
    rw [ih]
    grind

theorem restrict_norm (s full : List X) (v : X → Int) (sub : s.Sublist full) :
    norm s v ≤ norm full v := by
  induction sub with
  | slnil => exact Int.le_refl _
  | cons i _ ih =>
    have p : 0 ≤ v i*v i := by simpa [Int.pow_succ] using Int.sq_nonneg (v i)
    exact Int.le_trans ih (Int.le_add_of_nonneg_left p)
  | cons_cons _ _ ih => exact Int.add_le_add_left ih _

theorem lift_norm (plane : Plane full l W c N) (v : Y → Int) (z : Centered l c v)
    (sub : s.Sublist full) : norm s (cell l W v) ≤ N * norm l v := by
  apply Int.le_trans (restrict_norm _ _ _ sub)
  apply Int.le_of_eq
  unfold norm
  rw [← adjoint, dot_same _ _ _ _ (eigen plane v z), scale]
  rfl

theorem squares (s : List X) (u v : X → Int) (N : Int) :
    2*N*dot s v u ≤ N*N*norm s u + norm s v := by
  induction s with
  | nil => simp [norm,dot,total]
  | cons i s ih =>
    have h : 2*N*(v i*u i) ≤ N*N*(u i*u i) + v i*v i := by
      have e : N*N*(u i*u i) + v i*v i = 2*N*(v i*u i) + (v i-N*u i)^2 := by grind
      rw [e]
      exact Int.le_add_of_nonneg_right (Int.sq_nonneg _)
    simp only [norm,dot,total,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

theorem spectral (plane : Plane full l W c N) (sub : s.Sublist full)
    (pos : 0 < N) (u : X → Int) (r : Y → Int)
    (z : Centered l c r) (mean : Uniform l c (fun j => load s W u j - r j)) :
    norm l r ≤ N*norm s u := by
  have h := orth l c r _ z mean
  rw [dot_sub,adjoint] at h
  have e : dot s (cell l W r) u = norm l r := Int.sub_eq_zero.mp h
  have le := squares s u (cell l W r) N
  rw [e,Int.mul_assoc 2] at le
  have ht := lift_norm plane r z sub
  apply Int.le_of_mul_le_mul_left _ pos
  rw [← Int.mul_assoc]
  omega

theorem round (plane : Plane full l W c N) (sub : s.Sublist full)
    (pos : 0 < N) (x : X → Int) (z y r : Y → Int)
    (cmp : Uniform l c (load s W x))
    (zc : Centered l c z) (rc : Centered l c r)
    (mean : Uniform l c (fun j => load s W (box M (cell l W z)) j - r j))
    (step : ∀ j ∈ l, N*y j = N*z j - r j) :
    Round s l M N x (cell l W z) z y r := by
  refine ⟨step,?_,spectral plane sub pos _ r rc mean⟩
  have h := orth _ _ _ _ zc mean
  have e := orth _ _ _ _ zc cmp
  rw [dot_sub] at h ⊢
  rw [← adjoint,← adjoint,e]
  omega

theorem advance_dot (l : List X) (z y r f : X → Int)
    (step : ∀ j ∈ l, N*y j = N*z j - r j) :
    N * dot l y f = N * dot l z f - dot l r f := by
  induction l with
  | nil => simp [dot,total]
  | cons i l ih =>
    obtain ⟨p,t⟩ := List.forall_mem_cons.mp step
    specialize ih t
    have h : N*(y i*f i) = N*(z i*f i) - r i*f i := by
      rw [← Int.mul_assoc, p, Int.sub_mul, Int.mul_assoc]
    simp only [dot,total,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

theorem mass (plane : Plane full l W c N) (sub : s.Sublist full)
    (pos : 0 < N) (cap : 0 < M) (x : X → Int)
    (ok : ∀ i ∈ s, 0 ≤ x i ∧ x i ≤ M) (cmp : Uniform l c (load s W x))
    (z r : Nat → Y → Int) (T : Nat) (init : z 0 = fun _ => 0)
    (rc : ∀ t, t < T → Centered l c (r t))
    (mean : ∀ t, t < T → Uniform l c
       (fun j => load s W (box M (cell l W (z t))) j - r t j))
    (step : ∀ t, t < T → ∀ j ∈ l, N*z (t+1) j = N*z t j - r t j) :
    T*total s x ≤ 2*accum (fun t => total s (box M (cell l W (z t)))) T := by
  have zc (t : Nat) (ht : t ≤ T) : Centered l c (z t) := by
    induction t with
    | zero =>
      intro f
      rw [init]
      suffices ∀ a : List Y, dot a (fun _ => 0) (fun j => f (c j)) = 0 from this l
      intro a
      induction a with
      | nil => rfl
      | cons i a ih =>
        change 0 * f (c i) + dot a (fun _ => 0) (fun j => f (c j)) = 0
        rw [ih,Int.zero_mul]
        rfl
    | succ t ih =>
      intro f
      have e := advance_dot l _ _ _ (fun j => f (c j)) (step t ht)
      rw [ih (by omega) f,rc t ht f,Int.mul_zero,Int.zero_sub,Int.neg_zero] at e
      exact Int.eq_of_mul_eq_mul_left (show N ≠ 0 by omega) (by rw [Int.mul_zero]; exact e)
  apply TorusBox15.mass s l x (fun t => cell l W (z t)) z r pos cap ok T
  · rw [init]
    have h := zc 0 (by omega) (fun _ => 0)
    rw [init] at h
    exact h
  · exact fun t ht => round plane sub pos x _ _ _ cmp (zc t (by omega)) (rc t ht)
      (mean t ht) (step t ht)

def incidence (hit : Y → X → Bool) (j : Y) (i : X) : Int :=
  if hit j i then 1 else 0

omit [DecidableEq Y] in
theorem meetings (full : List X) (hit : Y → X → Bool) (j k : Y) :
    dot full (incidence hit j) (incidence hit k) =
      ((full.filter fun i => hit j i && hit k i).length : Int) := by
  induction full with
  | nil => rfl
  | cons i full ih =>
    change incidence hit j i * incidence hit k i +
      dot full (incidence hit j) (incidence hit k) = _
    rw [ih]
    cases h : hit j i <;> cases p : hit k i <;>
      simp [incidence,h,p] <;> omega

theorem of_meetings (hit : Y → X → Bool) (nd : l.Nodup)
    (degree : ∀ j ∈ l, ((full.filter (hit j)).length : Int) = N)
    (parallel : ∀ j ∈ l, ∀ k ∈ l, k ≠ j → c k = c j →
      (full.filter fun i => hit j i && hit k i).length = 0)
    (cross : ∀ j ∈ l, ∀ k ∈ l, c k ≠ c j →
      (full.filter fun i => hit j i && hit k i).length = 1) :
    Plane full l (incidence hit) c N := by
  refine ⟨nd,?_⟩
  intro j hj k hk
  rw [meetings]
  by_cases e : k = j
  · subst k
    simp [degree j hj]
  by_cases p : c k = c j
  · rw [parallel j hj k hk e p]
    simp [e,p]
  rw [cross j hj k hk p]
  simp [e,p]

#print axioms of_meetings
#print axioms adjoint
#print axioms eigen
#print axioms lift_norm
#print axioms spectral
#print axioms round
#print axioms mass

end Queens.TorusBridge16
