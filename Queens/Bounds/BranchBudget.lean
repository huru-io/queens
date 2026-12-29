import Queens.Bounds.FirstWitness

namespace Queens.BranchBudget

open Residual FirstWitness

/-- A bad row proposal falls back to the smallest domain. -/
structure Policy where
  suggest : Clues → Option Int := fun _ => none
  reject : Clues → Bool := fun _ => false

def Sound (n : Nat) (p : Policy) : Prop :=
  ∀ C, p.reject C = true → ¬ ∃ f, Completes n C f

inductive Answer where
  | yes (f : Board)
  | no
  | unknown

abbrev Report := Answer × Nat

def Good (n : Nat) (C : Clues) : Answer → Prop
  | .yes f => Completes n C f
  | .no => ¬ ∃ f, Completes n C f
  | .unknown => True

variable {n k b : Nat} {p : Policy} {C : Clues} {r : Int}

def row (p : Policy) (n : Nat) (C : Clues) : Int :=
  let i := (p.suggest C).getD (-1)
  if i ∈ rows n C then i else (choose n C).getD 0

theorem row_mem (p : Policy) (h : (rows n C).length = k+1) :
    row p n C ∈ rows n C := by
  obtain ⟨i,e,hi,_⟩ := choose_some h
  simp only [row,e]
  split
  · assumption
  · exact hi

def live (p : Policy) (n : Nat) (C : Clues) (r : Int) :=
  (candidates n C r).filter fun c => !p.reject ((r,c)::C)

theorem live_split (s : Sound n p) (hr : r ∈ rows n C) :
    (∃ f, Completes n C f) ↔ ∃ c ∈ live p n C r, ∃ f, Completes n ((r,c)::C) f := by
  rw [split_row hr]
  constructor
  · rintro ⟨c,hc,w⟩
    have e : p.reject ((r,c)::C) = false := Bool.eq_false_iff.mpr fun e => s _ e w
    exact ⟨c,List.mem_filter.mpr ⟨hc,by simp [e]⟩,w⟩
  · rintro ⟨c,hc,w⟩
    exact ⟨c,(List.mem_filter.mp hc).1,w⟩

/-- One unknown prevents a negative conclusion. A later witness can still win. -/
def pending : Answer → Answer
  | .yes f => .yes f
  | _ => .unknown

def scan (child : Int → Report) : List Int → Report
  | [] => (.no,0)
  | c::cs =>
    let a := child c
    match a.1 with
    | .yes f => (.yes f,a.2)
    | .no => let t := scan child cs; (t.1,a.2+t.2)
    | .unknown => let t := scan child cs; (pending t.1,a.2+t.2)

def Group (n : Nat) (C : Clues) (r : Int) (cs : List Int) : Answer → Prop
  | .yes f => Completes n C f
  | .no => ∀ c ∈ cs, ¬ ∃ f, Completes n ((r,c)::C) f
  | .unknown => True

variable {child : Int → Report} {cs : List Int}

theorem scan_good (h : ∀ c ∈ cs, Good n ((r,c)::C) (child c).1) :
    Group n C r cs (scan child cs).1 := by
  induction cs with
  | nil => simp [scan,Group]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := List.forall_mem_cons.mp h
    specialize ih ht
    cases e : (child c).1 <;> rw [e] at hc <;> simp only [scan,e]
    · exact forget hc
    · cases et : (scan child cs).1 <;> rw [et] at ih
      · exact ih
      · exact List.forall_mem_cons.mpr ⟨hc,ih⟩
      · trivial
    · cases et : (scan child cs).1 <;> rw [et] at ih
      · exact ih
      · trivial
      · trivial

theorem scan_count (h : ∀ c ∈ cs, (child c).2 ≤ b) : (scan child cs).2 ≤ cs.length * b := by
  induction cs with
  | nil => simp [scan]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := List.forall_mem_cons.mp h
    specialize ih ht
    cases e : (child c).1 <;> simp only [scan,e,List.length_cons,Nat.succ_mul] <;> omega

theorem scan_done (h : ∀ c ∈ cs, (child c).1 ≠ .unknown) :
    (scan child cs).1 ≠ .unknown := by
  induction cs with
  | nil => simp [scan]
  | cons c cs ih =>
    obtain ⟨hc,ht⟩ := List.forall_mem_cons.mp h
    cases e : (child c).1 <;> simp only [scan,e]
    · intro a; contradiction
    · exact ih ht
    · exact (hc e).elim

/-- For positive budget b and depth k, the visit count is at most (k + 1)b. A
forced move passes the whole budget to its child. -/
def visit (p : Policy) (n : Nat) : Nat → Nat → Clues → Report
  | 0, _, C => (match finish n C with | some f => .yes f | none => .no, 1)
  | k+1, b, C =>
    let i := row p n C
    let cs := live p n C i
    if cs.length > b then (.unknown,1) else
      let t := scan (fun c => visit p n k (b / cs.length) ((i,c)::C)) cs
      (t.1,1+t.2)

theorem visit_good (s : Sound n p) (h : (rows n C).length = k) (b : Nat) :
    Good n C (visit p n k b C).1 := by
  induction k generalizing C b with
  | zero =>
    have t := finish_correct h
    cases e : finish n C <;> rw [e] at t <;> simp only [visit,e] <;> exact t
  | succ k ih =>
    have hr := row_mem p h
    generalize er : row p n C = i at hr
    rw [visit,er]
    simp only
    split
    · trivial
    · let cs := live p n C i
      let step := fun c => visit p n k (b / cs.length) ((i,c)::C)
      have t : Group n C i cs (scan step cs).1 :=
        scan_good fun c _ => ih (by rw [decrement hr,h]; omega) _
      change Good n C (scan step cs).1
      cases e : (scan step cs).1 <;> rw [e] at t
      · exact t
      · intro w
        obtain ⟨c,hc,u⟩ := (live_split s hr).mp w
        exact t c hc u
      · trivial

theorem visit_count (p : Policy) (n k b : Nat) (C : Clues) (pos : 0 < b) :
    (visit p n k b C).2 ≤ (k+1)*b := by
  induction k generalizing C b with
  | zero => simpa [visit]
  | succ k ih =>
    rw [visit]
    generalize row p n C = i
    generalize live p n C i = xs
    simp only
    split
    · rw [Nat.succ_mul]; omega
    · rename_i h
      cases xs with
      | nil => simp only [scan,Nat.succ_mul]; omega
      | cons c cs =>
        let q := (c::cs).length
        have hq : 0 < q := Nat.succ_pos _
        have pay : 1 ≤ b / q := (Nat.le_div_iff_mul_le hq).mpr (by simpa [q] using Nat.le_of_not_gt h)
        have lim := scan_count (cs:=c::cs)
          (child:=fun j => visit p n k (b/q) ((i,j)::C)) (fun _ _ => ih _ _ pay)
        have bound : q * ((k+1)*(b/q)) ≤ (k+1)*b := by
          rw [Nat.mul_left_comm]
          exact Nat.mul_le_mul_left _ (Nat.mul_div_le b q)
        rw [Nat.succ_mul]
        rw [Nat.add_comm 1]
        exact Nat.add_le_add (Nat.le_trans lim bound) pos

/-- A witness needs only one affordable path. -/
def Cheap (p : Policy) (n : Nat) (f : Board) : Nat → Nat → Clues → Prop
  | 0, _, _ => True
  | k+1, b, C =>
    let i := row p n C
    let q := (live p n C i).length
    q ≤ b ∧ Cheap p n f k (b/q) ((i,f i)::C)

theorem scan_yes (j : Int) (hj : j ∈ cs) (w : ∃ f, (child j).1 = .yes f) :
    ∃ f, (scan child cs).1 = .yes f := by
  induction cs with
  | nil => simp at hj
  | cons c cs ih =>
    cases e : (child c).1 <;> simp only [scan,e]
    · exact ⟨_,rfl⟩
    · rcases List.mem_cons.mp hj with h|h
      · subst j; simp [e] at w
      · exact ih h
    · rcases List.mem_cons.mp hj with h|h
      · subst j; simp [e] at w
      · obtain ⟨f,hf⟩ := ih h
        exact ⟨f,by rw [hf]; rfl⟩

theorem cheap_yes {f : Board} (s : Sound n p) (h : (rows n C).length = k)
    (w : Completes n C f) (a : Cheap p n f k b C) :
    ∃ g, (visit p n k b C).1 = .yes g := by
  induction k generalizing C b with
  | zero =>
    have t := finish_correct h
    cases e : finish n C with
    | none => rw [e] at t; exact (t ⟨f,w⟩).elim
    | some g => exact ⟨g,by simp [visit,e]⟩
  | succ k ih =>
    have hr := row_mem p h
    rw [Cheap] at a
    rw [visit]
    generalize er : row p n C = i at hr a ⊢
    obtain ⟨lo,hi⟩ := mem_indices.mp (mem_rows.mp hr).1
    have wi : Completes n ((i,f i)::C) f :=
      ⟨w.1,List.forall_mem_cons.mpr ⟨⟨lo,hi,rfl⟩,w.2⟩⟩
    have good : p.reject ((i,f i)::C) = false :=
      Bool.eq_false_iff.mpr fun e => s _ e ⟨f,wi⟩
    have mem : f i ∈ live p n C i := List.mem_filter.mpr
      ⟨(restrict_completion w).2.1 ⟨i,hr⟩,by simp [good]⟩
    simp only [ite_eq_right (Nat.not_lt.mpr a.1)]
    exact scan_yes _ mem (ih (by rw [decrement hr,h]; omega) wi a.2)

/-- Exhaustion only requires enough units for the product of surviving
    widths on each path. The predicate is for analysis and is never run. -/
def Covers (p : Policy) (n : Nat) : Nat → Nat → Clues → Prop
  | 0, _, _ => True
  | k+1, b, C =>
    let i := row p n C
    let cs := live p n C i
    cs.length ≤ b ∧ ∀ c ∈ cs, Covers p n k (b / cs.length) ((i,c)::C)

theorem cover_done (h : Covers p n k b C) : (visit p n k b C).1 ≠ .unknown := by
  induction k generalizing C b with
  | zero => cases e : finish n C <;> simp [visit,e]
  | succ k ih =>
    rw [Covers] at h
    simp only [visit,ite_eq_right (Nat.not_lt.mpr h.1)]
    exact scan_done fun c hc => ih (h.2 c hc)

theorem scan_no (cs : List Int) (t : (scan child cs).1 = .no) :
    ∀ c ∈ cs, (child c).1 = .no := by
  induction cs with
  | nil => simp
  | cons c cs ih =>
    cases e : (child c).1 <;> simp only [scan,e] at t
    · contradiction
    · exact List.forall_mem_cons.mpr ⟨e,ih t⟩
    · cases et : (scan child cs).1 <;> simp [et,pending] at t

theorem no_covers (h : (visit p n k b C).1 = .no) : Covers p n k b C := by
  induction k generalizing C b with
  | zero => trivial
  | succ k ih =>
    rw [visit] at h
    simp only at h
    split at h
    · contradiction
    · rename_i he
      rw [Covers]
      exact ⟨Nat.le_of_not_gt he,fun c hc => ih (scan_no _ h c hc)⟩

theorem universal (p : Policy) (C : Clues) (h : (n+1)^k ≤ b) :
    Covers p n k b C := by
  induction k generalizing C b with
  | zero => trivial
  | succ k ih =>
    rw [Covers]
    let i := row p n C
    let cs := live p n C i
    have width : cs.length ≤ n+1 := by
      have u : (candidates n C i).length ≤ (indices n).length := List.length_filter_le _ _
      have v : cs.length ≤ (candidates n C i).length := List.length_filter_le _ _
      simp [indices] at u
      omega
    rw [Nat.pow_succ] at h
    have u := Nat.le_trans (Nat.mul_le_mul_left ((n+1)^k) width) h
    have pos : 0 < (n+1)^k := Nat.pow_pos (Nat.succ_pos _)
    refine ⟨Nat.le_trans (Nat.le_mul_of_pos_left _ pos) u,?_⟩
    intro c hc
    exact ih _ ((Nat.le_div_iff_mul_le (List.length_pos_of_mem hc)).mpr u)

theorem scan_found {f : Board} (h : (scan child cs).1 = .yes f) :
    ∃ c ∈ cs, (child c).1 = .yes f := by
  induction cs with
  | nil => simp [scan] at h
  | cons c cs ih =>
    cases e : (child c).1 <;> simp only [scan,e] at h
    · exact ⟨c,List.mem_cons_self,e.trans h⟩
    · obtain ⟨j,hj,t⟩ := ih h
      exact ⟨j,List.mem_cons_of_mem _ hj,t⟩
    · have t : (scan child cs).1 = .yes f := by
        cases et : (scan child cs).1 <;> simp [et,pending] at h
        rw [h]
      obtain ⟨j,hj,u⟩ := ih t
      exact ⟨j,List.mem_cons_of_mem _ hj,u⟩

theorem found_cheap {f : Board} (s : Sound n p) (size : (rows n C).length = k)
    (h : (visit p n k b C).1 = .yes f) : Cheap p n f k b C := by
  induction k generalizing C b with
  | zero => trivial
  | succ k ih =>
    have hr := row_mem p size
    rw [visit] at h
    rw [Cheap]
    generalize er : row p n C = i at hr h ⊢
    simp only at h
    split at h
    · contradiction
    · rename_i e
      obtain ⟨c,_,hc⟩ := scan_found h
      have dec : (rows n ((i,c)::C)).length = k := by rw [decrement hr,size]; omega
      have t := visit_good s dec (b/(live p n C i).length)
      rw [hc] at t
      change Completes n ((i,c)::C) f at t
      have eq : f i = c := (t.2 (i,c) List.mem_cons_self).2.2
      refine ⟨Nat.le_of_not_gt e,?_⟩
      simp only [eq]
      exact ih dec hc

theorem yes_iff (s : Sound n p) (size : (rows n C).length = k) :
    (∃ g, (visit p n k b C).1 = .yes g) ↔
    ∃ f, Completes n C f ∧ Cheap p n f k b C := by
  constructor
  · rintro ⟨g,e⟩
    have h := visit_good s size b
    rw [e] at h
    exact ⟨g,h,found_cheap s size e⟩
  · rintro ⟨_,w,a⟩
    exact cheap_yes s size w a

theorem no_iff (s : Sound n p) (size : (rows n C).length = k) :
    (visit p n k b C).1 = .no ↔
    (¬ ∃ f, Completes n C f) ∧ Covers p n k b C := by
  have h := visit_good s size b
  constructor
  · intro e
    rw [e] at h
    exact ⟨h,no_covers e⟩
  · rintro ⟨no,all⟩
    cases e : (visit p n k b C).1 with
    | yes f => rw [e] at h; exact (no ⟨f,h⟩).elim
    | no => rfl
    | unknown => exact (cover_done all e).elim

def run (p : Policy) (n : Nat) (C : Clues) (b : Nat) : Report :=
  if p.reject C then (.no,1) else visit p n (rows n C).length b C

theorem run_good (s : Sound n p) (C : Clues) (b : Nat) : Good n C (run p n C b).1 := by
  unfold run
  split
  · exact s _ (by assumption)
  · exact visit_good s rfl b

theorem run_count (p : Policy) (n : Nat) (C : Clues) (pos : 0 < b) :
    (run p n C b).2 ≤ ((rows n C).length+1)*b := by
  unfold run
  split
  · rw [Nat.succ_mul]; simp only; omega
  · exact visit_count _ _ _ _ _ pos

def solve (p : Policy) (n : Nat) (C : Clues) : Option Board :=
  match (run p n C ((n+1)^(rows n C).length)).1 with
  | .yes f => some f
  | _ => none

theorem solve_correct (s : Sound n p) (C : Clues) : Correct n C (solve p n C) := by
  let b := (n+1)^(rows n C).length
  have d : (run p n C b).1 ≠ .unknown := by
    unfold run
    split
    · intro a; contradiction
    · exact cover_done (universal _ _ (Nat.le_refl _))
  have h := run_good s C b
  unfold solve
  cases e : (run p n C b).1 <;> rw [e] at h
  · exact h
  · exact h
  · exact (d e).elim

#print axioms run_good
#print axioms run_count
#print axioms yes_iff
#print axioms no_iff
#print axioms solve_correct

end Queens.BranchBudget
