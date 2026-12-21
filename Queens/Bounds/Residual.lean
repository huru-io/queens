import Queens.Bounds.Queens

namespace Queens.Residual

def rows (n : Nat) (C : Clues) : List Int :=
  (indices n).filter (fun r => (C.lookup r).isNone)

/-- All fixed columns and both fixed diagonal labels are removed in the original coordinates. -/
def candidates (n : Nat) (C : Clues) (r : Int) : List Int :=
  (indices n).filter (fun c => C.all (fun q =>
    decide (c ≠ q.2 ∧ r+c ≠ q.1+q.2 ∧ r-c ≠ q.1-q.2)))

@[simp] theorem mem_rows {n C r} : r ∈ rows n C ↔ r ∈ indices n ∧ C.lookup r = none := by
  simp [rows]

@[simp] theorem mem_candidates {n C r c} :
    c ∈ candidates n C r ↔ c ∈ indices n ∧ ∀ q ∈ C, Safe r c q.1 q.2 := by
  simp [candidates,Safe]

private theorem lookup_mem {C : Clues} {r c : Int} (h : C.lookup r = some c) :
    (r,c) ∈ C := by
  obtain ⟨l,m,rfl,_⟩ := List.lookup_eq_some_iff.mp h
  simp

private theorem symSafe {r s c d : Int} (h : Safe r c s d) : Safe s d r c := by
  unfold Safe at *
  omega

/-- Fixed-square checks, independent of the residual search. -/
def Valid (n : Nat) (C : Clues) : Prop :=
  (∀ q ∈ C, q.1 ∈ indices n ∧ q.2 ∈ indices n ∧ C.lookup q.1 = some q.2) ∧
  (∀ p ∈ C, ∀ q ∈ C, p.1 ≠ q.1 → Safe p.1 p.2 q.1 q.2)

/-- An assignment has one coordinate per free row, with its original label. -/
abbrev Choices (n : Nat) (C : Clues) := {r // r ∈ rows n C} → Int

def Feasible (n : Nat) (C : Clues) (g : Choices n C) : Prop :=
  (∀ r, g r ∈ candidates n C r.val) ∧
  ∀ r s, r.val ≠ s.val → Safe r.val (g r) s.val (g s)

def restrictFree {n C} (f : Board) : Choices n C := fun r => f r.val

def assemble {n C} (g : Choices n C) (r : Int) : Int :=
  if h : r ∈ rows n C then g ⟨r,h⟩ else (C.lookup r).getD 0

private theorem assemble_given {n C} (g : Choices n C) {r c : Int}
    (h : C.lookup r = some c) : assemble g r = c := by
  have off : r ∉ rows n C := fun hr => by simpa [h] using (mem_rows.mp hr).2
  simp [assemble,off,h]

theorem restrict_assemble {n C} (g : Choices n C) : restrictFree (assemble g) = g := by
  funext r
  simp [restrictFree,assemble,r.property]

theorem restrict_completion {n C f} (h : Completes n C f) :
    Valid n C ∧ Feasible n C (restrictFree f) := by
  have clue (q : Int × Int) (hq : q ∈ C) := h.2 q hq
  have both (q : Int × Int) (hq : q ∈ C) : q.1 ∈ indices n ∧ q.2 ∈ indices n := by
    obtain ⟨lo,hi,eq⟩ := clue q hq
    exact ⟨mem_indices.mpr ⟨lo,hi⟩,mem_indices.mpr (eq ▸ h.1.1 q.1 lo hi)⟩
  have pair (x y : Int) (hx : x ∈ indices n) (hy : y ∈ indices n) (ne : x ≠ y) :=
    h.1.2 x y (mem_indices.mp hx).1 (mem_indices.mp hx).2
      (mem_indices.mp hy).1 (mem_indices.mp hy).2 ne
  constructor
  · constructor
    · intro q hq
      refine ⟨(both q hq).1,(both q hq).2,?_⟩
      cases e : C.lookup q.1 with
      | some d =>
        have e' := (clue (q.1,d) (lookup_mem e)).2.2
        simp only [Option.some.injEq]
        exact e'.symm.trans (clue q hq).2.2
      | none =>
        have k := List.lookup_eq_none_iff.mp e q hq
        simp at k
    · intro p hp q hq ne
      rw [← (clue p hp).2.2, ← (clue q hq).2.2]
      exact pair _ _ (both p hp).1 (both q hq).1 ne
  · refine ⟨?_,?_⟩
    · intro r
      have ⟨rb,free⟩ := mem_rows.mp r.property
      obtain ⟨lo,hi⟩ := mem_indices.mp rb
      refine mem_candidates.mpr ⟨mem_indices.mpr (h.1.1 _ lo hi),?_⟩
      intro q hq
      rw [← (clue q hq).2.2]
      have ne : r.val ≠ q.1 := by simpa using List.lookup_eq_none_iff.mp free q hq
      exact pair _ _ rb (both q hq).1 ne
    · intro r s ne
      exact pair _ _ (mem_rows.mp r.property).1 (mem_rows.mp s.property).1 ne

theorem assemble_completion {n C} {g : Choices n C} (valid : Valid n C)
    (good : Feasible n C g) : Completes n C (assemble g) := by
  have casesRow (r : Int) (hr : r ∈ indices n) :
      (∃ h : r ∈ rows n C, assemble g r = g ⟨r,h⟩) ∨
      (∃ c, (r,c) ∈ C ∧ assemble g r = c) := by
    cases e : C.lookup r with
    | some c => exact Or.inr ⟨c,lookup_mem e,assemble_given g e⟩
    | none =>
      have h := mem_rows.mpr ⟨hr,e⟩
      exact Or.inl ⟨h,by simp [assemble,h]⟩
  have against {r} (hr : r ∈ rows n C) {s c} (hq : (s,c) ∈ C) :
      Safe r (g ⟨r,hr⟩) s c := (mem_candidates.mp (good.1 ⟨r,hr⟩)).2 _ hq
  constructor
  · constructor
    · intro r lo hi
      rcases casesRow r (mem_indices.mpr ⟨lo,hi⟩) with ⟨h,e⟩ | ⟨c,h,e⟩
      · rw [e]
        exact mem_indices.mp (mem_candidates.mp (good.1 ⟨r,h⟩)).1
      · rw [e]
        exact mem_indices.mp (valid.1 _ h).2.1
    · intro r s lr ur ls us ne
      rcases casesRow r (mem_indices.mpr ⟨lr,ur⟩) with ⟨a,x⟩ | ⟨c,a,x⟩ <;>
        rcases casesRow s (mem_indices.mpr ⟨ls,us⟩) with ⟨b,y⟩ | ⟨d,b,y⟩ <;> rw [x,y]
      · exact good.2 ⟨r,a⟩ ⟨s,b⟩ ne
      · exact against a b
      · exact symSafe (against b a)
      · exact valid.2 _ a _ b ne
  · intro q hq
    obtain ⟨rb,_,e⟩ := valid.1 q hq
    obtain ⟨lo,hi⟩ := mem_indices.mp rb
    exact ⟨lo,hi,assemble_given g e⟩

theorem assemble_restrict {n C f} (h : Completes n C f) {r : Int} (hr : r ∈ indices n) :
    assemble (restrictFree (n:=n) (C:=C) f) r = f r := by
  cases e : C.lookup r with
  | none => simp [assemble,restrictFree,mem_rows.mpr ⟨hr,e⟩]
  | some c =>
    rw [assemble_given _ e]
    exact (h.2 _ (lookup_mem e)).2.2.symm

theorem exists_completion_iff (n : Nat) (C : Clues) :
    (∃ f, Completes n C f) ↔ Valid n C ∧ ∃ g, Feasible n C g := by
  constructor
  · rintro ⟨f,h⟩
    obtain ⟨v,g⟩ := restrict_completion h
    exact ⟨v,_,g⟩
  · rintro ⟨v,g,h⟩
    exact ⟨_,assemble_completion v h⟩

/-- Cartesian product of labelled candidate lists. Values outside rs are immaterial. -/
def enumerate (D : Int → List Int) : List Int → List Board
  | [] => [fun _ => 0]
  | r::rs => (enumerate D rs).flatMap fun f =>
    (D r).map fun c x => if x = r then c else f x

theorem enumerate_sound {D rs f} (hf : f ∈ enumerate D rs) :
    ∀ r ∈ rs, f r ∈ D r := by
  induction rs generalizing f with
  | nil => simp
  | cons r rs ih =>
    obtain ⟨g,hg,hf'⟩ := List.mem_flatMap.mp hf
    obtain ⟨c,hc,rfl⟩ := List.mem_map.mp hf'
    intro x hx
    by_cases e : x = r
    · subst x
      simpa using hc
    · simpa [e] using ih hg x ((List.mem_cons.mp hx).resolve_left e)

theorem enumerate_complete {D : Int → List Int} {rs : List Int} {f : Board} (h : ∀ r ∈ rs, f r ∈ D r) :
    ∃ g ∈ enumerate D rs, ∀ r ∈ rs, g r = f r := by
  induction rs with
  | nil => exact ⟨_,List.mem_cons_self,by simp⟩
  | cons r rs ih =>
    obtain ⟨g,hg,ag⟩ := ih (fun x hx => h x (by simp [hx]))
    refine ⟨_,List.mem_flatMap.mpr ⟨g,hg,List.mem_map.mpr ⟨f r,h _ (by simp),rfl⟩⟩,?_⟩
    intro x hx
    by_cases e : x = r
    · simp [e]
    · simpa [e] using ag x ((List.mem_cons.mp hx).resolve_left e)

def CheckPairs (rs : List Int) (f : Board) : Prop :=
  ∀ r ∈ rs, ∀ s ∈ rs, r ≠ s → Safe r (f r) s (f s)

instance (rs : List Int) (f : Board) : Decidable (CheckPairs rs f) := by
  unfold CheckPairs Safe
  infer_instance

instance (n : Nat) (C : Clues) : Decidable (Valid n C) := by
  unfold Valid Safe
  infer_instance

/-- Enumerate only free-row choices, check their diagonals, and restore the clues. -/
def search (n : Nat) (C : Clues) : List Board :=
  let rs := rows n C
  if Valid n C then
    ((enumerate (candidates n C) rs).filter (fun f => decide (CheckPairs rs f))).map
      (fun f => assemble (restrictFree (n:=n) (C:=C) f))
  else []

theorem search_sound {n C f} (h : f ∈ search n C) : Completes n C f := by
  unfold search at h
  split at h
  next v =>
    obtain ⟨g,hg,rfl⟩ := List.mem_map.mp h
    obtain ⟨hg,ok⟩ := List.mem_filter.mp hg
    have chk := of_decide_eq_true ok
    exact assemble_completion v ⟨fun r => enumerate_sound hg _ r.property,
      fun r s ne => chk _ r.property _ s.property ne⟩
  next => simp at h

theorem search_complete {n C f} (h : Completes n C f) :
    ∃ g ∈ search n C, ∀ r ∈ indices n, g r = f r := by
  obtain ⟨v,good⟩ := restrict_completion h
  have elig : ∀ r ∈ rows n C, f r ∈ candidates n C r := fun r hr => good.1 ⟨r,hr⟩
  obtain ⟨g,hg,agree⟩ := enumerate_complete elig
  have ok : CheckPairs (rows n C) g := by
    intro r hr s hs ne
    rw [agree r hr, agree s hs]
    exact good.2 ⟨r,hr⟩ ⟨s,hs⟩ ne
  have e : restrictFree (n:=n) (C:=C) g = restrictFree f := by
    funext r
    exact agree _ r.property
  refine ⟨assemble (restrictFree (n:=n) (C:=C) g), ?_, ?_⟩
  · unfold search
    simp only [v, ↓reduceIte]
    exact List.mem_map.mpr ⟨g,List.mem_filter.mpr ⟨hg,decide_eq_true ok⟩,rfl⟩
  · rw [e]
    exact fun _ hr => assemble_restrict h hr

#print axioms search_sound
#print axioms search_complete
#print axioms exists_completion_iff
#print axioms restrict_assemble
#print axioms assemble_restrict
end Queens.Residual
