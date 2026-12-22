import Queens.Bounds.BranchBudget

namespace Queens.OrdinarySpec

open FirstWitness (Correct Exact Oracle columns construct)
variable {n : Nat} {C : Clues} {f : Board} {q : List Int}

/-- Equality of absolute coordinate differences is diagonal attack. -/
theorem chess (r c s d : Int) :
    Safe r c s d ↔ c ≠ d ∧ (r-s).natAbs ≠ (c-d).natAbs := by
  unfold Safe
  simp only [Ne,Int.natAbs_eq_natAbs_iff]
  omega

/-- Finite coordinate-level legality used at the parser boundary.
    The row and column tests are separate from both diagonal tests. -/
def Legal (n : Nat) (C : Clues) : Prop :=
  (∀ p ∈ C, p.1 ∈ indices n ∧ p.2 ∈ indices n) ∧
  (C.map Prod.fst).Nodup ∧ (C.map Prod.snd).Nodup ∧
  (C.map fun p => p.1+p.2).Nodup ∧ (C.map fun p => p.1-p.2).Nodup

instance (n : Nat) (C : Clues) : Decidable (Legal n C) := by
  unfold Legal
  infer_instance

theorem legal_iff : Legal n C ↔
    (∀ p ∈ C, p.1 ∈ indices n ∧ p.2 ∈ indices n) ∧ C.Pairwise Symmetry.apart := by
  unfold Symmetry.apart
  simp only [Legal,List.Nodup,List.pairwise_map,List.pairwise_and_iff]

theorem legal_length (h : Legal n C) : C.length ≤ n := by
  have a := h.2.1.length_le_of_subset (l₂ := indices n) (by
    intro i hi
    obtain ⟨e,he,rfl⟩ := List.mem_map.mp hi
    exact (h.1 e he).1)
  simpa [indices] using a

theorem legal_of_completion (h : Completes n C f) (nd : C.Nodup) : Legal n C := by
  rw [legal_iff]
  constructor
  · intro p hp
    obtain ⟨l,r,e⟩ := h.2 p hp
    rw [←e,mem_indices,mem_indices]
    exact ⟨⟨l,r⟩,h.1.1 _ l r⟩
  · apply nd.imp_of_mem
    intro p s hp hs ne
    obtain ⟨l,r,e⟩ := h.2 p hp
    obtain ⟨ll,rr,ee⟩ := h.2 s hs
    have diff : p.1 ≠ s.1 := by
      intro eq
      exact ne (Prod.ext eq (e.symm.trans ((congrArg f eq).trans ee)))
    have good := h.1.2 _ _ l r ll rr diff
    rw [e,ee] at good
    exact ⟨diff,good⟩

private theorem distinct {A : Type} {f : A → Int} {xs : List A} (nd : xs.Nodup)
    (h : (xs.map f).Nodup) {r s : A} (hr : r ∈ xs) (hs : s ∈ xs)
    (ne : r ≠ s) : f r ≠ f s := by
  induction xs with
  | nil => contradiction
  | cons x xs ih =>
    obtain ⟨_,hd⟩ := List.nodup_cons.mp nd
    obtain ⟨absent,rest⟩ := List.nodup_cons.mp h
    rcases List.mem_cons.mp hr with eq | a
    · subst r
      intro same
      exact absent (List.mem_map.mpr ⟨s,(List.mem_cons.mp hs).resolve_left (Ne.symm ne),same.symm⟩)
    rcases List.mem_cons.mp hs with eq | b
    · subst s
      exact fun same => absent (List.mem_map.mpr ⟨r,a,same⟩)
    exact ih hd rest a b

/-- Precisely the difference between strict four-line uniqueness and
    the lab's residual validity predicate on typed clue lists. -/
theorem strict_iff : Legal n C ↔ Residual.Valid n C ∧ C.Nodup := by
  constructor
  · intro h
    have nd : C.Nodup :=
      (List.pairwise_map.mp h.2.1).imp (fun ne eq => ne (congrArg Prod.fst eq))
    refine ⟨⟨?_,?_⟩,nd⟩
    · intro p hp
      obtain ⟨l,r⟩ := h.1 p hp
      refine ⟨l,r,List.lookup_eq_some_iff.mpr ?_⟩
      obtain ⟨xs,ys,e⟩ := List.mem_iff_append.mp hp
      refine ⟨xs,ys,e,?_⟩
      have uniq := h.2.1
      rw [e,List.map_append] at uniq
      intro a ha
      have ne := (List.nodup_append.mp uniq).2.2 _ (List.mem_map_of_mem ha) p.1
        (List.mem_map_of_mem List.mem_cons_self)
      simpa using Ne.symm ne
    · intro p hp z hz ne
      have diff : p ≠ z := fun e => ne (congrArg Prod.fst e)
      exact ⟨distinct nd h.2.2.1 hp hz diff,distinct nd h.2.2.2.1 hp hz diff,
        distinct nd h.2.2.2.2 hp hz diff⟩
  · rintro ⟨⟨bounds,apart⟩,nd⟩
    rw [legal_iff]
    refine ⟨fun p hp => ⟨(bounds p hp).1,(bounds p hp).2.1⟩,?_⟩
    apply nd.imp_of_mem
    intro p z hp hz ne
    have h : p.1 ≠ z.1 := by
      intro eq
      have a := (bounds p hp).2.2
      rw [eq,(bounds z hz).2.2] at a
      exact ne (Prod.ext eq (Option.some.inj a.symm))
    exact ⟨h,apart _ hp _ hz h⟩

def points (n : Nat) (f : Board) := (indices n).map fun r => (r,f r)

theorem present (p : Int × Int) :
    p ∈ points n f ↔ p.1 ∈ indices n ∧ f p.1 = p.2 := by
  rcases p with ⟨r,c⟩
  simp [points]
  grind

theorem graph : (Legal n (points n f) ∧ C ⊆ points n f) ↔ Completes n C f := by
  have nd : (indices n).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp fun ne eq => ne (by omega))
  constructor
  · rintro ⟨⟨bounds,_,col,up,down⟩,cover⟩
    refine ⟨⟨?_,?_⟩,?_⟩
    · intro r lo hi
      exact mem_indices.mp (bounds (r,f r) ((present _).mpr
        ⟨mem_indices.mpr ⟨lo,hi⟩,rfl⟩)).2
    · intro r s lr ur ls us ne
      have a := (mem_indices (n:=n)).mpr ⟨lr,ur⟩
      have b := (mem_indices (n:=n)).mpr ⟨ls,us⟩
      simp only [points,List.map_map,Function.comp_def] at col up down
      exact ⟨distinct nd col a b ne,distinct nd up a b ne,distinct nd down a b ne⟩
    · intro p hp
      obtain ⟨inside,hit⟩ := (present _).mp (cover hp)
      exact ⟨(mem_indices.mp inside).1,(mem_indices.mp inside).2,hit⟩
  · intro ok
    have full : Completes n (points n f) f := by
      refine ⟨ok.1,?_⟩
      intro p hp
      obtain ⟨inside,hit⟩ := (present _).mp hp
      exact ⟨(mem_indices.mp inside).1,(mem_indices.mp inside).2,hit⟩
    have unique : (points n f).Nodup :=
      List.pairwise_map.mpr (nd.imp (fun ne e => ne (congrArg Prod.fst e)))
    refine ⟨legal_of_completion full unique,?_⟩
    intro p hp
    obtain ⟨lo,hi,hit⟩ := ok.2 p hp
    exact (present _).mpr ⟨mem_indices.mpr ⟨lo,hi⟩,hit⟩

def check (n : Nat) (C : Clues) (q : List Int) : Bool :=
  let E := points n (fromList q)
  decide (q.length = n ∧ Legal n E ∧ C ⊆ E)

theorem check_iff : check n C q = true ↔ q.length = n ∧ Completes n C (fromList q) := by
  simp only [check,decide_eq_true_eq,graph]

theorem roundtrip (r : Int) (hr : r ∈ indices n) :
    fromList ((indices n).map f) r = f r := by
  obtain ⟨lo,hi⟩ := mem_indices.mp hr
  simp [fromList,indices,List.getElem?_range (show r.toNat < n by omega),
    Int.toNat_of_nonneg lo]

theorem reencode (len : q.length = n) : (indices n).map (fromList q) = q := by
  apply List.ext_getElem (by simp [indices,len])
  intro i _ hi
  simp [indices,fromList,List.getElem?_eq_getElem hi]

theorem encode (ok : Completes n C f) : check n C ((indices n).map f) = true := by
  have eq : points n (fromList ((indices n).map f)) = points n f :=
    List.map_congr_left (fun r hr => Prod.ext rfl (roundtrip r hr))
  rw [check_iff,← graph,eq]
  exact ⟨by simp [indices],graph.mpr ok⟩

theorem representation : check n C q = true ↔
    ∃ g, Completes n C g ∧ (indices n).map g = q := by
  constructor
  · intro h
    obtain ⟨len,ok⟩ := check_iff.mp h
    exact ⟨_,ok,reencode len⟩
  · rintro ⟨g,h,rfl⟩
    exact encode h

theorem feasible : (∃ xs, check n C xs = true) ↔ (∃ g, Completes n C g) := by
  constructor
  · rintro ⟨xs,h⟩
    exact ⟨_,(check_iff.mp h).2⟩
  · rintro ⟨g,h⟩
    exact ⟨_,encode h⟩

def CorrectOutput (n : Nat) (C : Clues) : Option (List Int) → Prop
  | none => ¬ ∃ xs, check n C xs = true
  | some xs => check n C xs = true

theorem printed {out : Option Board} (h : Correct n C out) :
    CorrectOutput n C (columns n out) := by
  cases out with
  | none => exact mt feasible.mp h
  | some f => exact encode h

theorem executable (n : Nat) (C : Clues) :
    CorrectOutput n C (columns n (FirstWitness.solve n C)) :=
  printed (FirstWitness.solve_correct n C)

/-- Keep the last occurrence of each identical coordinate pair. -/
def dedup : Clues → Clues
  | [] => []
  | p::C => if p ∈ C then dedup C else p :: dedup C

theorem mem_dedup (p : Int × Int) (C : Clues) : p ∈ dedup C ↔ p ∈ C := by
  induction C with
  | nil => rfl
  | cons x xs ih =>
    by_cases h : x ∈ xs
    · simp [dedup,h,ih]; grind
    · simp [dedup,h,ih]

theorem unique (C : Clues) : (dedup C).Nodup := by
  induction C with
  | nil => exact List.nodup_nil
  | cons x xs ih =>
    by_cases h : x ∈ xs <;> simp [dedup,h,ih,mem_dedup]

theorem same : Completes n (dedup C) f ↔ Completes n C f := by
  simp only [Completes,mem_dedup]

/-- The oracle's promise only concerns distinct in-bounds nonattacking clues. -/
def Promised (n : Nat) (oracle : Oracle) :=
  ∀ xs, Legal n xs → (oracle xs = true ↔ ∃ q, check n xs q = true)

def guard (n : Nat) (oracle : Oracle) (C : Clues) :=
  if Legal n (dedup C) then oracle (dedup C) else false

theorem guarded {oracle : Oracle} (ok : Promised n oracle) : Exact n (guard n oracle) := by
  intro xs
  unfold guard
  split
  · rename_i legal
    rw [ok _ legal,feasible]
    exact exists_congr (fun _ => same)
  · rename_i bad
    constructor
    · intro h; contradiction
    · rintro ⟨g,hg⟩
      exact (bad (legal_of_completion (same.mpr hg) (unique _))).elim

theorem promised_reduction {oracle : Oracle} (ok : Promised n oracle) (C : Clues) :
    let result := construct (guard n oracle) n C
    CorrectOutput n C (columns n result.1) ∧ result.2 ≤ n * (Residual.rows n C).length ∧
      result.2 ≤ n*n := by
  obtain ⟨h,u,v⟩ := FirstWitness.reduction (guarded ok) C
  exact ⟨printed h,u,v⟩

/-- Natural budget sufficient for complete search under the default policy. -/
def budget (n : Nat) (C : Clues) := (n+1)^(Residual.rows n C).length

def counted (n : Nat) (C : Clues) : Option (List Int) × Nat :=
  let result := BranchBudget.run {} n C (budget n C)
  (columns n (match result.1 with
      | .yes g => some g
      | _ => none), result.2)

theorem counted_exact (n : Nat) (C : Clues) :
    CorrectOutput n C (counted n C).1 ∧
    (counted n C).2 ≤ ((Residual.rows n C).length+1) * budget n C := by
  have sound : BranchBudget.Sound n {} := by simp [BranchBudget.Sound]
  exact ⟨printed (BranchBudget.solve_correct sound C),
    BranchBudget.run_count {} n C (Nat.pow_pos (by omega))⟩

example : check 0 [] [] = true := by decide +kernel
example : check 4 [(0,1)] [1,3,0,2] = true := by decide +kernel
example : check 4 [(0,1),(0,1)] [1,3,0,2] = true ∧ ¬ Legal 4 [(0,1),(0,1)] :=
  by decide +kernel
example : check 4 [(0,0)] [1,3,0,2] = false := by decide +kernel
example : check 4 [] [0,1,2,3] = false := by decide +kernel
example : check 4 [] [1,3,0] = false := by decide +kernel
example : check 4 [] [1,3,0,2,0] = false := by decide +kernel
example : check 4 [(4,0)] [1,3,0,2] = false := by decide +kernel
example : (counted 4 [(0,1)]).1 = some [1,3,0,2] := by decide +kernel
example : (counted 4 [(0,0)]).1 = none := by decide +kernel

#eval counted 8 [(0,1),(4,6)]
#eval counted 8 [(0,2),(1,5),(2,3),(4,7)]
#print axioms chess
#print axioms legal_iff
#print axioms legal_length
#print axioms legal_of_completion
#print axioms strict_iff
#print axioms graph
#print axioms check_iff
#print axioms representation
#print axioms feasible
#print axioms executable
#print axioms guarded
#print axioms promised_reduction
#print axioms counted_exact
end Queens.OrdinarySpec
