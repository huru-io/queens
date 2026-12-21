import Queens.Bounds.Queens

namespace Queens.BranchAffine

abbrev Cell := Int × Int
abbrev Expr := Board → Bool

/-- A cell bit reads an in-bounds row and its assigned column. -/
def bit (e : Cell) (f : Board) : Bool := decide (f e.1 = e.2)

/-- GF(2) sums. Repeating a summand twice cancels it. -/
def parity {α : Type} (term : α → Bool) : List α → Bool
  | [] => false
  | a :: as => Bool.xor (term a) (parity term as)

structure Affine where
  constant : Bool
  cells : List Cell

def Affine.eval (a : Affine) (f : Board) : Bool :=
  Bool.xor a.constant (parity (fun e => bit e f) a.cells)

def Vanishes (n : Nat) (C : Clues) (p : Expr) : Prop :=
  ∀ f, Completes n C f → p f = false

theorem parity_zero {α : Type} (term : α → Bool) (xs : List α)
    (h : ∀ x ∈ xs, term x = false) : parity term xs = false := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [parity, h x (by simp), ih (fun y hy => h y (by simp [hy]))]
    rfl

variable {n : Nat} {C : Clues} {r : Int}

/-- Passing columns may include false positives. Rejection requires a proof. -/
def Covers (n : Nat) (C : Clues) (r : Int) (live : List Int) : Prop :=
  ∀ c ∈ indices n, c ∉ live → ¬ ∃ f, Completes n ((r,c) :: C) f

theorem specialize {f : Board} (hr : r ∈ indices n) (sol : Completes n C f) :
    Completes n ((r,f r) :: C) f := by
  obtain ⟨lo,hi⟩ := mem_indices.mp hr
  exact ⟨sol.1,List.forall_mem_cons.mpr ⟨⟨lo,hi,rfl⟩,sol.2⟩⟩

theorem merge {live : List Int} (hr : r ∈ indices n) (cover : Covers n C r live)
    {p : Expr} (children : ∀ c ∈ live, Vanishes n ((r,c) :: C) p) :
    Vanishes n C p := by
  intro f sol
  have child := specialize hr sol
  obtain ⟨lo,hi⟩ := mem_indices.mp hr
  have hc := mem_indices.mpr (sol.1.1 r lo hi)
  have member : f r ∈ live := by
    exact Classical.byContradiction (fun missing => cover _ hc missing ⟨f,child⟩)
  exact children (f r) member f child

/-- Each branch may use a different linear combination to derive the same equation.
Only equality on actual solutions of that branch is required. -/
theorem merge_affine {live : List Int} (hr : r ∈ indices n) (cover : Covers n C r live)
    (a : Affine) (terms : Int → List Affine)
    (valid : ∀ c ∈ live, ∀ t ∈ terms c, Vanishes n ((r,c) :: C) t.eval)
    (combine : ∀ c ∈ live, ∀ f, Completes n ((r,c) :: C) f →
      a.eval f = parity (fun t => t.eval f) (terms c)) :
    Vanishes n C a.eval := by
  apply merge hr cover
  intro c hc f sol
  rw [combine c hc f sol]
  exact parity_zero _ _ (fun t ht => valid c hc t ht f sol)

private theorem row_parity (cs : List Int) (unique : cs.Nodup) (f : Board) :
    parity (fun c => bit (r,c) f) cs = decide (f r ∈ cs) := by
  induction cs with
  | nil => simp [parity]
  | cons c cs ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp unique
    rw [parity, ih tail]
    by_cases selected : f r = c
    · simp [bit,selected,absent]
    · simp [bit,selected]

/-- The affine expression can have a different value on each surviving branch.
Add the bits of the branches predicting one to obtain a common equation. -/
theorem merge_predictions {live : List Int} (hr : r ∈ indices n)
    (cover : Covers n C r live) (a : Affine) (ones : List Int) (unique : ones.Nodup)
    (values : ∀ c ∈ live, ∀ f, Completes n ((r,c) :: C) f →
      a.eval f = decide (c ∈ ones)) :
    Vanishes n C (fun f => Bool.xor (a.eval f) (parity (fun c => bit (r,c) f) ones)) := by
  apply merge hr cover
  intro c hc f sol
  have chosen : f r = c := (sol.2 (r,c) (by simp)).2.2
  simp only [row_parity (r := r) ones unique f, chosen, values c hc f sol]
  simp

/-- A conditional equation is equivalent to the quadratic equation x_e A = 0. -/
theorem guard_iff (hr : r ∈ indices n) (c : Int) (a : Affine) :
    Vanishes n ((r,c) :: C) a.eval ↔
    Vanishes n C (fun f => bit (r,c) f && a.eval f) := by
  constructor
  · intro child f sol
    by_cases h : f r = c
    · subst c
      simp [child f (specialize hr sol)]
    · simp [bit,h]
  · intro guarded f sol
    have base : Completes n C f :=
      ⟨sol.1, fun q h => sol.2 q (List.mem_cons_of_mem _ h)⟩
    have chosen : f r = c := (sol.2 (r,c) (by simp)).2.2
    simpa [bit,chosen] using guarded f base

/-- Distinct branches may contribute different affine equations. They need not
belong to the same row. Each bit is multiplied by its own branch equation. -/
theorem combine_guards (rules : List (Cell × Affine))
    (valid : ∀ t ∈ rules, t.1.1 ∈ indices n ∧ Vanishes n (t.1 :: C) t.2.eval) :
    Vanishes n C (fun f => parity (fun t => bit t.1 f && t.2.eval f) rules) := by
  intro f sol
  apply parity_zero
  intro t ht
  obtain ⟨hr,child⟩ := valid t ht
  exact (guard_iff hr t.1.2 t.2).mp child f sol

theorem contradiction (h : Vanishes n C (fun _ => true)) : ¬ ∃ f, Completes n C f := by
  rintro ⟨f,sol⟩
  exact Bool.noConfusion (h f sol)

#print axioms merge_affine
#print axioms merge_predictions
#print axioms guard_iff
#print axioms combine_guards
#print axioms contradiction

end Queens.BranchAffine
