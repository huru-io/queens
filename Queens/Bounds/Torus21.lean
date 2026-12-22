import Queens.Bounds.TorusGram15
import Queens.Bounds.TorusBridge16
import Queens.Bounds.Common

namespace Queens.Torus21
open TorusBox15 TorusBridge16

inductive Kind where
  | row | col | plus | minus
  deriving DecidableEq

open Kind
variable {X Y : Type} {s : List X} {l : List Y} {W : Y → X → Int}
  {c : Y → Kind} {n k h : Int}

def size (m L : Int) : Kind → Int
  | row | col => m
  | plus | minus => L

def mark (c : Y → Kind) (a : Kind) (j : Y) : Int := if c j = a then 1 else 0
def cross (c : Y → Kind) (a : Kind) (j : Y) : Int := 1 - mark c a j

def gram (s : List X) (W : Y → X → Int) (c : Y → Kind) (j t : Y) :=
  dot s (W j) (W t) - cross c (c j) t

def lower (m k h : Int) : Kind → Int
  | row | col => m - 2*k
  | plus | minus => m - 2*k - h

/-- Raw incidence hypotheses only. No signed system or solution assumed. -/
structure Data (s : List X) (l : List Y) (W : Y → X → Int)
    (c : Y → Kind) (n k h : Int) : Prop where
  distinct : l.Nodup
  bits : ∀ j ∈ l, ∀ i ∈ s, W j i = 0 ∨ W j i = 1
  counts : ∀ a, total l (mark c a) = size (n-k) (n-k+h) a
  one : ∀ i ∈ s, ∀ a, cell l W (mark c a) i = 1
  pair : ∀ j ∈ l, ∀ t ∈ l, j ≠ t → dot s (W j) (W t) ≤ cross c (c j) t
  degree : ∀ j ∈ l, lower (n-k) k h (c j) ≤ total s (W j) ∧ total s (W j) ≤ n-k

theorem constant (s : List X) (v f : X → Int) (d : Int)
    (cond : ∀ i ∈ s, v i * f i = v i * d) :
    dot s v f = total s v * d := by
  induction s with
  | nil => simp [dot,total]
  | cons i s ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp cond
    change v i * f i + dot s v f = (v i + total s v) * d
    rw [a, ih b, Int.add_mul]

theorem partition (l : List Y) (c : Y → Kind) (v : Y → Int) :
    total l v = dot l (mark c row) v + dot l (mark c col) v +
      dot l (mark c plus) v + dot l (mark c minus) v := by
  induction l with
  | nil => simp [dot,total]
  | cons j l ih =>
    cases hc : c j <;> simp [dot,total,mark,hc] at ih ⊢ <;> omega

theorem outside (data : Data s l W c n k h) (a : Kind) :
    total l (cross c a) = 2*(n-k) + 2*(n-k+h) - size (n-k) (n-k+h) a := by
  have p := partition l c (fun _ => 1)
  have v : total l (cross c a) = total l (fun _ => 1) - total l (mark c a) := by
    clear data p
    induction l with
    | nil => simp [total]
    | cons j l ih =>
      simp only [total,List.map_cons,List.sum_cons,cross] at *
      omega
  have d (b : Kind) : dot l (mark c b) (fun _ => 1) = size (n-k) (n-k+h) b := by
    rw [constant _ _ _ 1 (by intros; rfl), data.counts, Int.mul_one]
  rw [v, p, d, d, d, d, data.counts]
  simp only [size]
  omega

theorem four (data : Data s l W c n k h) (i : X) (hi : i ∈ s) :
    total l (fun j => W j i) = 4 := by
  rw [partition l c]
  have q (a : Kind) : dot l (mark c a) (fun j => W j i) = 1 := data.one i hi a
  rw [q,q,q,q]
  rfl

theorem degreeSq (data : Data s l W c n k h) (j : Y) (hj : j ∈ l) :
    gram s W c j j = total s (W j) := by
  have a : dot s (W j) (W j) = total s (W j)*1 :=
    constant _ _ _ _ (fun i hi => by rcases data.bits j hj i hi with h|h <;> simp [h])
  simp [gram,a,cross,mark]

theorem rowsum (hp : 0 ≤ h) (data : Data s l W c n k h) (j : Y) (hj : j ∈ l) :
    n-9*k-5*h ≤ total l (gram s W c j) := by
  have e (i : X) (hi : i ∈ s) : cell l W (fun _ => 1) i = 4 := by
    simpa [TorusBridge16.cell,dot] using four data i hi
  have a := adjoint s l W (fun _ => 1) (W j)
  rw [dot_permute s, constant s _ _ 4 (fun i hi => by rw [e i hi])] at a
  have v (t : Y) : dot s (W j) (W t) = load s W (W j) t := dot_permute _ _ _
  have out := outside data (c j)
  have lowerBound := (data.degree j hj).1
  have eq : total l (gram s W c j) = total s (W j)*4 - total l (cross c (c j)) := by
    rw [← a]
    clear data a lowerBound out hj e
    induction l with
    | nil => simp [dot,total]
    | cons t l ih =>
      simp only [total,gram,List.map_cons,List.sum_cons,dot,Int.one_mul] at *
      unfold load dot total at *
      have := v t
      omega
  rw [eq,out]
  cases ha : c j <;> simp [ha,size,lower] at lowerBound ⊢ <;> omega

theorem weighted (l : List Y) (b x : Y → Int) (D g m : Int)
    (nn : ∀ j ∈ l, 0 ≤ b j)
    (box : TorusGram15.Box l m g D x) :
    total l b * D ≤ m * dot l b x ∧ g * dot l b x ≤ total l b * D := by
  induction l with
  | nil => simp [dot,total]
  | cons j l ih =>
    obtain ⟨first,rest⟩ := List.forall_mem_cons.mp nn
    obtain ⟨a,r⟩ := List.forall_mem_cons.mp box
    obtain ⟨low,high⟩ := ih rest r
    have e := Int.mul_le_mul_of_nonneg_left a.1 first
    have f := Int.mul_le_mul_of_nonneg_left a.2 first
    change (b j + total l b) * D ≤ m * (b j * x j + dot l b x) ∧
      g * (b j * x j + dot l b x) ≤ (b j + total l b) * D
    grind

theorem loads (s : List X) (l : List Y) (W : Y → X → Int) (c : Y → Kind)
    (x : Y → Int) (D : Int) (eq : ∀ j ∈ l, dot l (gram s W c j) x = D)
    (j : Y) (hj : j ∈ l) :
      load s W (TorusBridge16.cell l W x) j = D + dot l (cross c (c j)) x := by
    have e := eq j hj
    rw [dot_permute] at e
    change dot l x (fun t => dot s (W j) (W t) - cross c (c j) t) = D at e
    rw [dot_sub, dot_permute _ x (cross c (c j))] at e
    have z := adjoint s l W x (W j)
    rw [dot_permute s] at z
    have p : dot l x (fun t => dot s (W j) (W t)) = dot l x (load s W (W j)) :=
      dot_same _ _ _ _ (fun t _ => dot_permute _ _ _)
    rw [p,z] at e
    unfold load; omega

theorem uniform (data : Data s l W c n k h) (x : Y → Int) (D : Int)
    (eq : ∀ j ∈ l, dot l (gram s W c j) x = D) (a : Kind) :
    size (n-k) (n-k+h) a * (D + dot l (cross c a) x) =
      total s (TorusBridge16.cell l W x) := by
  let u := TorusBridge16.cell l W x
  have e := adjoint s l W (mark c a) u
  rw [constant l _ _ (D + dot l (cross c a) x) (by
    intro j hj
    by_cases h : c j = a
    · unfold u; rw [loads s l W c x D eq j hj,h]
    · simp [mark,h]), data.counts, dot_permute s,
    constant s _ _ 1 (fun i hi => by rw [data.one i hi a]), Int.mul_one] at e
  exact e

/-- Integer numerators and positive normalization. -/
structure Plan (s : List X) (l : List Y) (W : Y → X → Int) (c : Y → Kind)
    (n k h Z : Int) (u : X → Int) : Prop where
  positive : 0 < Z
  peak : ∀ i ∈ s, 0 ≤ u i ∧ (n-9*k-5*h)*u i ≤ Z
  lines : ∀ j ∈ l, size (n-k) (n-k+h) (c j) * load s W u j = (n-k)*Z

theorem normalize [DecidableEq Y] (data : Data s l W c n k h)
    (pins : 0 ≤ k) (pad : 0 ≤ h) (hg : 0 < n-9*k-5*h) :
    ∃ (Z : Int) (u : X → Int), Plan s l W c n k h Z u := by
  have hm : 0 < n-k := by omega
  obtain ⟨D,x,hd,he,b,_⟩ :=
    TorusGram15.matrix (m:=n-k) data.distinct (gram s W c) hg (by omega)
      (fun j hj => by rw [degreeSq data j hj]; exact (data.degree j hj).2)
      (fun j hj t ht ne => by have v := data.pair j hj t ht ne; unfold gram; omega)
      (rowsum pad data)
  let Z := D + dot l (cross c row) x
  have hz : 4*D ≤ Z := by
    have e := (weighted l (cross c row) x D _ _ (fun j _ => by
      simp [cross,mark]; split <;> omega) b).1
    rw [outside data row] at e
    simp only [size] at e
    have u := Int.mul_nonneg pad (Int.le_of_lt hd)
    apply Int.le_of_mul_le_mul_left _ hm
    unfold Z
    grind
  refine ⟨Z,TorusBridge16.cell l W x,by omega,?_,?_⟩
  · intro i hi
    have p := weighted l (fun j => W j i) x D _ _ (fun j hj => by
      rcases data.bits j hj i hi with h|h <;> omega) b
    rw [four data i hi,dot_permute] at p
    unfold TorusBridge16.cell
    refine ⟨Int.le_of_mul_le_mul_left ?_ hm,by omega⟩
    rw [Int.mul_zero]
    omega
  · intro j hj
    rw [loads s l W c x D he j hj, uniform data x D he (c j)]
    exact (uniform data x D he row).symm

/-- Physical coordinates are never taken modulo for checking the output. -/
def coord (a : Kind) (p : Int × Int) : Int :=
  match a with
  | row => p.1
  | col => p.2
  | plus => p.1 + p.2
  | minus => p.1 - p.2

def wrap (N : Int) (a : Kind) (z : Int) : Int :=
  match a with
  | row | col => z
  | plus | minus => z % N

abbrev Label := Kind × Int
def hits (N : Int) (j : Label) (p : Int × Int) : Int :=
  if wrap N j.1 (coord j.1 p) = j.2 then 1 else 0

def physical (a : Kind) (z : Int) (p : Int × Int) : Int :=
  if coord a p = z then 1 else 0

private theorem emptyClass (l : List Label) (N : Int) (p : Int × Int) (a : Kind)
    (miss : (a,wrap N a (coord a p)) ∉ l) :
    TorusBridge16.cell l (hits N) (mark Prod.fst a) p = 0 := by
  induction l with
  | nil => simp [TorusBridge16.cell,dot,total]
  | cons j l ih =>
    simp only [List.mem_cons,not_or] at miss
    change mark Prod.fst a j * hits N j p +
      TorusBridge16.cell l (hits N) (mark Prod.fst a) p = 0
    rw [ih miss.2]
    rcases j with ⟨b,z⟩
    by_cases h : b = a
    · subst b
      have ne : wrap N a (coord a p) ≠ z := fun e => miss.1 (by rw [e])
      simp [hits,ne]
    · simp [mark,h]

private theorem mono (s : List X) (u f g : X → Int)
    (nn : ∀ i ∈ s, 0 ≤ u i) (le : ∀ i ∈ s, f i ≤ g i) :
    dot s f u ≤ dot s g u := by
  induction s with
  | nil => simp [dot,total]
  | cons i s ih =>
    obtain ⟨a,b⟩ := List.forall_mem_cons.mp nn
    obtain ⟨d,e⟩ := List.forall_mem_cons.mp le
    exact Int.add_le_add (Int.mul_le_mul_of_nonneg_right d a) (ih b e)

variable {S : Clues} {labels : List Label} {Z : Int} {u : Int × Int → Int}

theorem diagonal (data : Data S labels (hits (n+h)) Prod.fst n k h)
    (plan : Plan S labels (hits (n+h)) Prod.fst n k h Z u)
    (hm : 0 < n-k) (hp : 0 ≤ h) (a : Kind) (z : Int)
    (diag : a = plus ∨ a = minus) :
    (n-k+h)*dot S (physical a z) u ≤ (n-k)*Z := by
  let j : Label := (a,wrap (n+h) a z)
  by_cases mem : j ∈ labels
  · have e := plan.lines j mem
    have f : size (n-k) (n-k+h) j.1 = n-k+h := by
      rcases diag with rfl | rfl <;> rfl
    rw [f] at e
    rw [← e]
    refine Int.mul_le_mul_of_nonneg_left (mono _ _ _ _ (fun i hi => (plan.peak i hi).1) ?_)
      (by omega)
    intro p _
    unfold physical hits j
    simp only
    split <;> rename_i hc
    · simp [hc]
    · split <;> omega
  · have zero : dot S (physical a z) u = 0 := by
      rw [dot_permute, constant _ _ _ 0, Int.mul_zero]
      intro p hp
      have ne : coord a p ≠ z := by
        intro eq
        have v := data.one p hp a
        rw [emptyClass labels _ p a (by rw [eq]; exact mem)] at v
        omega
      simp [physical,ne]
    rw [zero,Int.mul_zero]
    exact Int.mul_nonneg (by omega) (Int.le_of_lt plan.positive)

def IsAxis (a : Kind) := a = row ∨ a = col

theorem axis (plan : Plan S labels (hits (n+h)) Prod.fst n k h Z u)
    (hm : 0 < n-k) (a : Kind) (z : Int) (ax : IsAxis a)
    (mem : (a,z) ∈ labels) : dot S (physical a z) u = Z := by
  apply Int.eq_of_mul_eq_mul_left (show n-k ≠ 0 by omega)
  have e := plan.lines (a,z) mem
  rcases ax with rfl|rfl <;> exact e

/-- A sparse fractional completion. On every fixed clue the separate mass is Z.
    All other mass is carried by S, a subset of Common.pool. -/
structure Fractional (b : Nat) (C S : Clues) (h Z : Int) (u : Int × Int → Int) : Prop where
  legal : OrdinarySpec.Legal b C
  distinct : S.Nodup
  allowed : S ⊆ Common.pool b C
  positive : 0 < Z
  peak : ∀ p ∈ S, 0 ≤ u p ∧ ((b:Int) - 9*C.length - 5*h) * u p ≤ Z
  axes : ∀ a, IsAxis a → ∀ z ∈ indices b, z ∉ C.map (coord a) → dot S (physical a z) u = Z
  diags : ∀ a, (a = plus ∨ a = minus) → ∀ z, ((b:Int)-C.length+h)*dot S (physical a z) u
    ≤ ((b:Int)-C.length)*Z

theorem ordinary {b : Nat} {C : Clues}
    (legal : OrdinarySpec.Legal b C) (distinct : S.Nodup) (allowed : S ⊆ Common.pool b C)
    (axes : ∀ a, IsAxis a → ∀ z ∈ indices b, z ∉ C.map (coord a) → (a,z) ∈ labels)
    (data : Data S labels (hits (b+h)) Prod.fst b C.length h)
    (pad : 0 ≤ h) (gap : 0 < (b:Int) - 9*C.length - 5*h) :
    ∃ Z u, Fractional b C S h Z u := by
  obtain ⟨Z,u,plan⟩ := normalize data (by omega) pad gap
  refine ⟨Z,u,legal,distinct,allowed,plan.positive,plan.peak,?_,?_⟩
  · intro a ax z hz miss
    exact axis plan (by omega) a z ax (axes a ax z hz miss)
  · intro a d z
    exact diagonal data plan (by omega) pad a z d

#print axioms outside
#print axioms four
#print axioms degreeSq
#print axioms rowsum
#print axioms weighted
#print axioms loads
#print axioms uniform
#print axioms normalize
#print axioms diagonal
#print axioms axis
#print axioms ordinary
namespace Demo
def cells : Clues := (indices 6).flatMap fun i => (indices 6).map fun j => (i,j)
def labels6 : List Label :=
  (indices 6).map (fun i => (row,i)) ++ (indices 6).map (fun i => (col,i)) ++
  (indices 7).map (fun i => (plus,i)) ++ (indices 7).map (fun i => (minus,i))

set_option maxHeartbeats 2000000 in
set_option maxRecDepth 4096 in
theorem six : ∃ Z u, Fractional 6 [] cells 1 Z u := by
  apply ordinary (labels:=labels6) (by decide +kernel) (by decide +kernel)
    (by decide +kernel) _ _ (by decide) (by decide)
  · intro a ax z hz _
    rcases ax with rfl|rfl <;> simpa [labels6] using hz
  · constructor
    · decide +kernel
    · decide +kernel
    · intro a; cases a <;> decide +kernel
    · intro i hi a
      cases a
      all_goals revert hi i; decide +kernel
    · decide +kernel
    · decide +kernel
end Demo
#print axioms Demo.six
end Queens.Torus21
