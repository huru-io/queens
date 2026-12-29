import Queens.Bounds.Transport

namespace Queens.Common

open Symmetry (Point apart)
open OrdinarySpec (Legal points graph present legal_iff strict_iff legal_length)
open Residual (rows candidates mem_rows mem_candidates)

variable {n : Nat} {C S E : Clues} {p : Point} {f : Board}

/-- The actual physical cells in the residual instance. No coordinate compression. -/
def pool (n : Nat) (C : Clues) : Clues :=
  (rows n C).flatMap fun r => (candidates n C r).map fun c => (r,c)

theorem mem_pool : p ∈ pool n C ↔
    p.1 ∈ rows n C ∧ p.2 ∈ candidates n C p.1 := by
  rcases p with ⟨r,c⟩
  simp only [pool,List.mem_flatMap,List.mem_map,Prod.mk.injEq]
  grind

theorem available : p ∈ pool n C ↔
    (p.1 ∈ indices n ∧ p.2 ∈ indices n) ∧ ∀ q ∈ C, apart p q := by
  rw [mem_pool,mem_rows,mem_candidates,List.lookup_eq_none_iff]
  constructor
  · rintro ⟨⟨r,free⟩,c,safe⟩
    exact ⟨⟨r,c⟩,fun q h => ⟨bne_iff_ne.mp (free q h),safe q h⟩⟩
  · rintro ⟨⟨r,c⟩,good⟩
    exact ⟨⟨r,fun q h => bne_iff_ne.mpr (good q h).1⟩,c,fun q h => (good q h).2⟩

/-- Four simultaneous no-repeat conditions on a list of chosen cells. -/
def Independent (S : Clues) : Prop :=
  (S.map Prod.fst).Nodup ∧ (S.map Prod.snd).Nodup ∧
    (S.map (fun p => p.1+p.2)).Nodup ∧ (S.map (fun p => p.1-p.2)).Nodup

/-- The target cardinality uses the number of distinct legal clues. -/
def Selection (n : Nat) (C S : Clues) :=
  S ⊆ pool n C ∧ Independent S ∧ S.length = n-C.length

instance (n : Nat) (C S : Clues) : Decidable (Selection n C S) := by
  unfold Selection Independent
  infer_instance

theorem join (legal : Legal n C) (allowed : S ⊆ pool n C) (indep : Independent S) :
    Legal n (S ++ C) := by
  have residual : Legal n S := ⟨fun _ h => (available.mp (allowed h)).1,indep⟩
  apply legal_iff.mpr
  constructor
  · intro p hp
    rcases List.mem_append.mp hp with h|h
    · exact residual.1 p h
    · exact legal.1 p h
  · exact List.pairwise_append.mpr
      ⟨(legal_iff.mp residual).2,(legal_iff.mp legal).2,
        fun _ hp => (available.mp (allowed hp)).2⟩

/-- No larger common independent list exists, even on a NO instance. -/
theorem cardinality (legal : Legal n C) (allowed : S ⊆ pool n C)
    (indep : Independent S) : S.length ≤ n-C.length := by
  have bound := legal_length (join legal allowed indep)
  rw [List.length_append] at bound
  omega

def project (n : Nat) (C : Clues) (f : Board) :=
  (points n f).filter fun p => decide (p ∉ C)

@[simp] theorem projected : p ∈ project n C f ↔ p ∈ points n f ∧ p ∉ C := by
  simp [project]

/-- For a legal clue list, restricting a completion to unpinned cells gives exactly
`n - C.length` cells. Deduplicate arbitrary inputs first. -/
theorem project_ok (legal : Legal n C) (h : Completes n C f) :
    Selection n C (project n C f) := by
  obtain ⟨full,pins⟩ := graph.mpr h
  have allowed : project n C f ⊆ pool n C := by
    intro p hp
    obtain ⟨mem,free⟩ := projected.mp hp
    refine available.mpr ⟨full.1 p mem,?_⟩
    intro q hq
    exact (Transport.compatible full (pins hq) p mem).2.resolve_left
      (fun eq => free (eq ▸ hq))
  have sub : Legal n (project n C f) := legal_iff.mpr
    ⟨fun p hp => full.1 p (projected.mp hp).1,
      List.Pairwise.filter _ (legal_iff.mp full).2⟩
  refine ⟨allowed,sub.2,Nat.le_antisymm (cardinality legal allowed sub.2) ?_⟩
  have cover : points n f ⊆ project n C f ++ C := by
    intro p hp
    by_cases fixed : p ∈ C
    · exact List.mem_append.mpr (.inr fixed)
    · exact List.mem_append.mpr (.inl (projected.mpr ⟨hp,fixed⟩))
  have bound := (strict_iff.mp full).2.length_le_of_subset cover
  rw [List.length_append] at bound
  have len : (points n f).length = n := by simp [points,indices]
  omega

/-- Read the chosen cells and pins, in any order, by their physical row labels. -/
def lift (C S : Clues) := Transport.read (S ++ C)

theorem lift_points (legal : Legal n C) (sel : Selection n C S) :
    Completes n (S ++ C) (lift C S) ∧ points n (lift C S) ⊆ S ++ C := by
  have k := legal_length legal
  have size : (S ++ C).length = n := by rw [List.length_append,sel.2.2]; omega
  exact Transport.reassemble (join legal sel.1 sel.2.1) size
    (List.Subset.refl _) (List.Subset.refl _)

theorem lift_ok (legal : Legal n C) (sel : Selection n C S) :
    Completes n C (lift C S) := by
  have h := (lift_points legal sel).1
  exact ⟨h.1,fun p hp => h.2 p (List.mem_append.mpr (.inr hp))⟩

theorem completion_iff (legal : Legal n C) :
    (∃ f, Completes n C f) ↔ ∃ S, Selection n C S :=
  ⟨fun ⟨_,h⟩ => ⟨_,project_ok legal h⟩,fun ⟨_,s⟩ => ⟨_,lift_ok legal s⟩⟩

/-- Every selected cell occurs exactly once and no other free cell occurs. -/
theorem project_lift (legal : Legal n C) (sel : Selection n C S) :
    (project n C (lift C S)).Perm S := by
  obtain ⟨ok,sub⟩ := lift_points legal sel
  have inside := (graph.mpr ok).2
  have eq (p : Point) : p ∈ project n C (lift C S) ↔ p ∈ S := by
    rw [projected]
    constructor
    · rintro ⟨hp,free⟩
      exact (List.mem_append.mp (sub hp)).resolve_right free
    · intro hp
      exact ⟨inside (List.mem_append.mpr (.inl hp)),
        fun pinned => ((available.mp (sel.1 hp)).2 p pinned).1 rfl⟩
  have nd := (strict_iff.mp (join legal sel.1 sel.2.1)).2
  have src := (strict_iff.mp (graph.mpr ok).1).2
  have ndf : (project n C (lift C S)).Nodup := List.Pairwise.filter _ src
  rw [List.perm_iff_count]
  intro p
  simp only [ndf.count,(List.nodup_append.mp nd).1.count,eq p]

/-- The opposite round trip preserves every on-board column, in row order. -/
theorem lift_project (legal : Legal n C) (h : Completes n C f) :
    (indices n).map (lift C (project n C f)) = (indices n).map f := by
  have sub := (lift_points legal (project_ok legal h)).2
  have pins := (graph.mpr h).2
  apply List.map_congr_left
  intro r hr
  let g := lift C (project n C f)
  have mem : (r,g r) ∈ points n f := by
    rcases List.mem_append.mp (sub ((present (r,g r)).mpr ⟨hr,rfl⟩)) with free | fixed
    · exact (projected.mp free).1
    · exact pins fixed
  exact ((present (r,g r)).mp mem).2.symm

/-- An additional predicate can prohibit arbitrary free cells, in either model. -/
theorem masked (legal : Legal n C) (allow : Point → Prop) :
    (∃ f, Completes n C f ∧ ∀ p ∈ project n C f, allow p) ↔
    (∃ S, Selection n C S ∧ ∀ p ∈ S, allow p) := by
  constructor
  · rintro ⟨f,h,ok⟩
    exact ⟨_,project_ok legal h,ok⟩
  · rintro ⟨s,h,ok⟩
    exact ⟨_,lift_ok legal h,fun p hp => ok p ((project_lift legal h).mem_iff.mp hp)⟩

/-- For arbitrary lists of integer clue pairs, remove identical copies first.
    All other invalidities are rejected by the explicit legality conjunct. -/
theorem arbitrary (n : Nat) (C : Clues) :
    (∃ f, Completes n C f) ↔
      Legal n (OrdinarySpec.dedup C) ∧ ∃ S, Selection n (OrdinarySpec.dedup C) S := by
  constructor
  · rintro ⟨f,h⟩
    have ok := OrdinarySpec.same.mpr h
    have legal := OrdinarySpec.legal_of_completion ok (OrdinarySpec.unique C)
    exact ⟨legal,_,project_ok legal ok⟩
  · rintro ⟨legal,S,sel⟩
    exact ⟨_,OrdinarySpec.same.mp (lift_ok legal sel)⟩

/-- A finite solution can be reconstructed and checked in the explicit-list model. -/
theorem printed (legal : Legal n C) (sel : Selection n C S) :
    OrdinarySpec.check n C ((indices n).map (lift C S)) = true :=
  OrdinarySpec.encode (lift_ok legal sel)

/-- The unclaimed axes after deleting an arbitrary distinct list of labels. -/
def free (n : Nat) (used : List Int) := (indices n).filter fun r => decide (r ∉ used)

theorem free_size {used : List Int} (uniq : used.Nodup) (sub : used ⊆ indices n) :
    (free n used).length = n-used.length := by
  have nd : (indices n).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp fun ne eq => ne (by omega))
  have free_mem (r : Int) : r ∈ free n used ↔ r ∈ indices n ∧ r ∉ used := by
    simp only [free,List.mem_filter,decide_eq_true_eq]
  have all : (free n used ++ used).Nodup := by
    apply List.nodup_append.mpr
    refine ⟨List.Pairwise.filter _ nd,uniq,?_⟩
    intro i hi j hj eq
    exact ((free_mem i).mp hi).2 (eq ▸ hj)
  have perm : (free n used ++ used).Perm (indices n) := by
    rw [List.perm_iff_count]
    intro r
    have iffmem : r ∈ free n used ++ used ↔ r ∈ indices n := by
      rw [List.mem_append,free_mem]
      by_cases e : r ∈ used
      · simp [e,sub e]
      · simp [e]
    simp only [all.count,nd.count,iffmem]
  have eq := perm.length_eq
  rw [List.length_append] at eq
  have len : (indices n).length = n := by simp [indices]
  omega

theorem rows_eq_free : rows n C = free n (C.map Prod.fst) := by
  unfold rows free
  apply List.filter_congr
  intro r _
  apply Bool.eq_iff_iff.mpr
  simp only [Option.isNone_iff_eq_none,List.lookup_eq_none_iff,decide_eq_true_eq,
    List.mem_map,bne_iff_ne]
  grind

theorem free_rows (legal : Legal n C) : (rows n C).length = n-C.length := by
  rw [rows_eq_free,free_size legal.2.1,List.length_map]
  intro i hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact (legal.1 _ hp).1

theorem free_columns (legal : Legal n C) :
    (free n (C.map Prod.snd)).length = n-C.length := by
  rw [free_size legal.2.2.1,List.length_map]
  intro i hi
  obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hi
  exact (legal.1 _ hp).2

/-- The target can equivalently be stated as a lower bound on the common size. -/
theorem at_least (legal : Legal n C) :
    (∃ f, Completes n C f) ↔
    ∃ S : Clues, S ⊆ pool n C ∧ Independent S ∧ (rows n C).length ≤ S.length := by
  rw [completion_iff legal,free_rows legal]
  constructor
  · rintro ⟨s,h₁,h₂,h₃⟩
    exact ⟨s,h₁,h₂,Nat.le_of_eq h₃.symm⟩
  · rintro ⟨s,h₁,h₂,h₃⟩
    exact ⟨s,h₁,h₂,Nat.le_antisymm (cardinality legal h₁ h₂) h₃⟩

example : Selection 0 [] [] := by decide +kernel
example : Selection 4 [(0,1)] [(3,2),(1,3),(2,0)] := by decide +kernel
example : (indices 4).map (lift [(0,1)] [(3,2),(1,3),(2,0)]) = [1,3,0,2] :=
  by decide +kernel
example : ¬ Selection 4 [(0,1)] [(3,2),(1,3)] := by decide +kernel
example : ¬ Selection 4 [] [(0,0),(1,1),(2,2),(3,3)] := by decide +kernel
example : ¬ Selection 4 [(0,0)] [(1,3),(2,0),(3,2)] := by decide +kernel
example : Selection 4 [(0,1),(1,3),(2,0),(3,2)] [] := by decide +kernel

#print axioms available
#print axioms join
#print axioms cardinality
#print axioms project_ok
#print axioms lift_ok
#print axioms completion_iff
#print axioms project_lift
#print axioms lift_project
#print axioms masked
#print axioms arbitrary
#print axioms printed
#print axioms free_rows
#print axioms free_columns
#print axioms at_least
end Queens.Common
