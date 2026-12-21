import Std

namespace Queens.SparseDescent

/-- Equality lines use a signed residual. Upper bounds only charge excess. -/
def err (upper : Bool) (x : Int) := if upper then max x 0 else x
def sq (x : Int) := x*x

theorem scalar (upper : Bool) (x s : Int) :
    sq (err upper (x+s)) - sq (err upper x) ≤ 2*s*err upper x + sq s := by
  have e : sq (x+s) - sq x = 2*s*x + sq s := by unfold sq; grind
  cases upper
  · simpa [err] using Int.le_of_eq e
  · by_cases hx : 0 ≤ x
    · have top : sq (max (x+s) 0) ≤ sq (x+s) := by
        by_cases h : 0 ≤ x+s
        · simp [Int.max_eq_left h]
        · have := Int.mul_nonneg (show 0 ≤ -(x+s) by omega) (show 0 ≤ -(x+s) by omega)
          simp [sq,Int.max_eq_right (show x+s ≤ 0 by omega)]
          grind
      simp [err,Int.max_eq_left hx]
      omega
    · have top : sq (max (x+s) 0) ≤ sq s := by
        by_cases h : 0 ≤ x+s
        · rw [Int.max_eq_left h]
          exact Int.mul_self_le_mul_self h (by omega)
        · rw [Int.max_eq_right (show x+s ≤ 0 by omega)]
          unfold sq
          have pos : 0 ≤ s*s := by
            by_cases a : s ≥ 0
            · exact Int.mul_nonneg a a
            · have := Int.mul_nonneg (show 0 ≤ -s by omega) (show 0 ≤ -s by omega)
              grind
          omega
      simpa [err,Int.max_eq_right (show x ≤ 0 by omega),sq] using top

theorem comparator (upper : Bool) (x y : Int) (hy : err upper y = 0) :
    sq (err upper x) ≤ err upper x * (x-y) := by
  cases upper
  · simp [err] at hy
    simp [err,sq,hy]
  · simp [err] at hy ⊢
    by_cases hx : 0 ≤ x
    · rw [Int.max_eq_left hx]
      exact Int.mul_le_mul_of_nonneg_left (by omega) hx
    · simp [sq,Int.max_eq_right (show x ≤ 0 by omega)]

variable {A B : Type}

def total (xs : List A) (f : A → Int) := (xs.map f).sum

theorem mono (xs : List A) (f g : A → Int) (h : ∀ a ∈ xs, f a ≤ g a) :
    total xs f ≤ total xs g := by
  induction xs with
  | nil => exact Int.le_refl _
  | cons a xs ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp h
    exact Int.add_le_add a (ih b)

theorem lin (xs : List A) (f g : A → Int) (u v : Int) :
    total xs (fun a => u*f a+v*g a) = u*total xs f+v*total xs g := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,Int.mul_add] at ih ⊢
    omega

theorem plus (xs : List A) (f g : A → Int) :
    total xs (fun a => f a + g a) = total xs f + total xs g := by
  simpa only [Int.one_mul] using lin xs f g 1 1

theorem minus (xs : List A) (f g : A → Int) :
    total xs (fun a => f a - g a) = total xs f - total xs g := by
  simpa only [Int.one_mul,Int.neg_mul,Int.sub_eq_add_neg] using lin xs f g 1 (-1)

theorem scale (xs : List A) (f : A → Int) (u : Int) :
    total xs (fun a => u*f a) = u*total xs f := by
  simpa only [Int.zero_mul,Int.add_zero] using lin xs f f u 0

theorem constant (xs : List A) (u : Int) :
    total xs (fun _ => u) = xs.length*u := by
  induction xs with
  | nil => simp [total]
  | cons a xs ih =>
    simp only [total,List.map_cons,List.sum_cons,List.length_cons,Int.natCast_add,
      Int.natCast_one,Int.add_mul,Int.one_mul] at ih ⊢
    omega

theorem swap (xs : List A) (ys : List B) (f : A → B → Int) :
    total xs (fun a => total ys (f a)) = total ys (fun b => total xs (fun a => f a b)) := by
  induction xs with
  | nil => change 0 = total ys (fun _ => 0); rw [constant,Int.mul_zero]
  | cons a xs ih =>
    change total ys (f a) + total xs (fun a => total ys (f a)) =
      total ys (fun b => f a b + total xs (fun a => f a b))
    rw [plus,ih]

structure Line (A : Type) where
  hit : A → Bool
  upper : Bool
  target : Int

def coeff (l : Line A) (a : A) : Int := if l.hit a then 1 else 0
def raw (cells : List A) (x : A → Int) (l : Line A) :=
  total cells (fun a => coeff l a * x a) - l.target
def error (cells : List A) (x : A → Int) (l : Line A) :=
  err l.upper (raw cells x l)
def objective (cells : List A) (ls : List (Line A)) (x : A → Int) :=
  total ls (fun l => sq (error cells x l))
def gradient (cells : List A) (ls : List (Line A)) (x : A → Int) (a : A) :=
  total ls (fun l => coeff l a * error cells x l)
def degree (ls : List (Line A)) (a : A) :=
  total ls (fun l => coeff l a)

theorem dot (cells : List A) (ls : List (Line A)) (x y : A → Int)
    (ok : ∀ l ∈ ls, error cells y l = 0) :
    objective cells ls x ≤ total cells (fun a => (x a-y a)*gradient cells ls x a) := by
  have h := mono ls (fun l => sq (error cells x l))
    (fun l => error cells x l * (raw cells x l - raw cells y l))
    (fun l hl => comparator l.upper _ _ (ok l hl))
  refine Int.le_trans h (Int.le_of_eq ?_)
  unfold gradient
  simp only [←scale]
  rw [swap cells ls (fun a l => (x a-y a)*(coeff l a*error cells x l))]
  apply congrArg List.sum
  apply List.map_congr_left
  intro l _
  have e : raw cells x l - raw cells y l =
      total cells (fun a => coeff l a*x a - coeff l a*y a) := by
    unfold raw
    rw [minus]
    omega
  rw [e,←scale]
  apply congrArg List.sum
  apply List.map_congr_left
  intro a _
  grind

variable [DecidableEq A]

def move (x : A → Int) (a : A) (s : Int) (c : A) := x c + if c=a then s else 0

omit [DecidableEq A] in
theorem perm_mass (f : A → Int) {xs ys : List A} (p : xs.Perm ys) :
    total xs f = total ys f := by
  induction p with
  | nil => rfl
  | cons a p ih => simp only [total,List.map_cons,List.sum_cons] at ih ⊢; omega
  | swap a b xs => simp only [total,List.map_cons,List.sum_cons]; omega
  | trans _ _ ih₁ ih₂ => exact ih₁.trans ih₂

theorem raw_move (cells : List A) (x : A → Int) (a : A) (s : Int) (l : Line A)
    (nd : cells.Nodup) (ha : a ∈ cells) :
    raw cells (move x a s) l = raw cells x l + coeff l a*s := by
  have p := List.perm_cons_erase ha
  have e (f : A → Int) :
      raw cells f l = coeff l a*f a + total (cells.erase a) (fun c => coeff l c*f c) - l.target := by
    unfold raw
    rw [perm_mass _ p]
    rfl
  rw [e,e]
  have same : total (cells.erase a) (fun c => coeff l c*move x a s c) =
      total (cells.erase a) (fun c => coeff l c*x c) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro c hc
    simp [move,(nd.mem_erase_iff.mp hc).1]
  rw [same]
  simp [move,Int.mul_add]
  omega

theorem delta (cells : List A) (ls : List (Line A)) (x : A → Int) (a : A) (s : Int)
    (nd : cells.Nodup) (ha : a ∈ cells) :
    objective cells ls (move x a s) - objective cells ls x ≤
    2*s*gradient cells ls x a + sq s * degree ls a := by
  unfold objective gradient degree
  rw [←minus,←lin]
  apply mono
  intro l _
  unfold error
  rw [raw_move _ _ _ _ _ nd ha]
  by_cases h : l.hit a
  · simpa [coeff,h] using scalar l.upper (raw cells x l) s
  · simp [coeff,h]

/-- A weak local stability condition also covers equality at the threshold. -/
def Stable (cells : List A) (ls : List (Line A)) (x : A → Int) (top step : Int) :=
  ∀ a ∈ cells, ∀ s : Int, ((x a < top ∧ s = step) ∨ (0 < x a ∧ s = -step)) →
    -sq step ≤ objective cells ls (move x a s) - objective cells ls x

theorem direction (cells : List A) (ls : List (Line A)) (x : A → Int) (top step : Int)
    (nd : cells.Nodup) (hs : 0 < step) (stable : Stable cells ls x top step)
    (a : A) (ha : a ∈ cells) (deg : degree ls a ≤ 4) :
    (x a < top → -5*step ≤ 2*gradient cells ls x a) ∧
    (0 < x a → 2*gradient cells ls x a ≤ 5*step) := by
  have b := Int.mul_le_mul_of_nonneg_left deg (Int.mul_nonneg
    (show 0 ≤ step by omega) (show 0 ≤ step by omega))
  constructor
  · intro h
    have d := Int.le_trans (stable a ha step (.inl ⟨h,rfl⟩)) (delta _ _ _ _ _ nd ha)
    apply Int.le_of_mul_le_mul_left _ hs
    unfold sq at d
    rw [Int.mul_assoc] at d
    rw [Int.mul_left_comm step (-5),Int.mul_left_comm step 2]
    omega
  · intro h
    have d := Int.le_trans (stable a ha (-step) (.inr ⟨h,rfl⟩)) (delta _ _ _ _ _ nd ha)
    apply Int.le_of_mul_le_mul_left _ hs
    unfold sq at d
    rw [Int.mul_assoc] at d
    simp only [Int.neg_mul,Int.mul_neg,Int.neg_neg] at d
    rw [Int.mul_left_comm step 2,Int.mul_left_comm step 5]
    omega

omit [DecidableEq A] in
theorem cell_bound (g x y top step : Int) (hs : 0 < step)
    (hx : 0 ≤ x ∧ x ≤ top) (hy : 0 ≤ y ∧ y ≤ top)
    (dir : (x < top → -5*step ≤ 2*g) ∧ (0 < x → 2*g ≤ 5*step)) :
    2*((x-y)*g) ≤ 5*step*top := by
  have c : 0 ≤ 5*step := by omega
  rw [Int.mul_left_comm,Int.mul_comm (x-y)]
  rcases Int.lt_trichotomy y x with lt|eq|gt
  · exact Int.le_trans (Int.mul_le_mul_of_nonneg_right (dir.2 (by omega)) (by omega))
      (Int.mul_le_mul_of_nonneg_left (by omega) c)
  · rw [eq,Int.sub_self,Int.mul_zero]
    exact Int.mul_nonneg c (by omega)
  · have d := Int.mul_le_mul_of_nonpos_right (dir.1 (by omega)) (show x-y ≤ 0 by omega)
    refine Int.le_trans d ?_
    rw [Int.neg_mul,Int.neg_mul,←Int.mul_neg]
    exact Int.mul_le_mul_of_nonneg_left (by omega) c

theorem bound (cells : List A) (ls : List (Line A)) (x y : A → Int) (top step : Int)
    (nd : cells.Nodup) (hs : 0 < step) (stable : Stable cells ls x top step)
    (deg : ∀ a ∈ cells, degree ls a ≤ 4)
    (box : ∀ a ∈ cells, (0 ≤ x a ∧ x a ≤ top) ∧ (0 ≤ y a ∧ y a ≤ top))
    (ok : ∀ l ∈ ls, error cells y l = 0) :
    2*objective cells ls x ≤ cells.length * (5*step*top) := by
  have d := Int.mul_le_mul_of_nonneg_left (dot cells ls x y ok) (by decide : (0:Int) ≤ 2)
  rw [←scale] at d
  refine Int.le_trans d ?_
  rw [←constant cells]
  apply mono
  intro a ha
  exact cell_bound _ _ _ _ _ hs (box a ha).1 (box a ha).2
    (direction cells ls x top step nd hs stable a ha (deg a ha))

/-- Clear the denominator of both the weights and the comparator.
    The unit interval is [0,top] and a normalized 1/K step has size step. -/
theorem normalized (cells : List A) (ls : List (Line A)) (x y : A → Int)
    (top step K : Int) (hk : 0 < K) (grid : top = K*step)
    (nd : cells.Nodup) (hs : 0 < step) (stable : Stable cells ls x top step)
    (deg : ∀ a ∈ cells, degree ls a ≤ 4)
    (box : ∀ a ∈ cells, (0 ≤ x a ∧ x a ≤ top) ∧ (0 ≤ y a ∧ y a ≤ top))
    (ok : ∀ l ∈ ls, error cells y l = 0) :
    2*K*objective cells ls x ≤ 5*cells.length*sq top := by
  have b := Int.mul_le_mul_of_nonneg_left
    (bound cells ls x y top step nd hs stable deg box ok) (show 0 ≤ K by omega)
  calc
    _ = K*(2*objective cells ls x) := by grind
    _ ≤ K*(cells.length*(5*step*top)) := b
    _ = _ := by unfold sq; grind

#print axioms scalar
#print axioms dot
#print axioms delta
#print axioms direction
#print axioms bound
#print axioms normalized
end Queens.SparseDescent
