import Queens.Bounds.Audit168.Incidence

namespace Queens.Audit168
open Torus21 Torus21.Kind Finset

variable {n h : ℕ} {C : Clues} {a : Kind} {z : ℤ}

def free (n : ℕ) (C : Clues) (a : Kind) := axis n \ (C.map (coord a)).toFinset

theorem count_free (ok : OrdinarySpec.Legal n C) (ax : IsAxis a) :
    #(free n C a) = n - C.length := by
  have sub : (C.map (coord a)).toFinset ⊆ axis n := by
    intro z hz
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp (List.mem_toFinset.mp hz)
    rcases ax with rfl|rfl
    · exact List.mem_toFinset.mpr (ok.1 q hq).1
    · exact List.mem_toFinset.mpr (ok.1 q hq).2
  have nd : (C.map (coord a)).Nodup := by
    rcases ax with rfl|rfl
    · exact ok.2.1
    · exact ok.2.2.1
  rw [free,card_sdiff_of_subset sub,card_axis,List.toFinset_card_of_nodup nd,List.length_map]

theorem choose (N : ℕ) (C : Clues) (a : Kind) :
    ∃ D : Finset ℤ, D ⊆ axis N ∧ #D = N - C.length ∧
      ∀ q ∈ C, atLine N a q ∉ D := by
  let T := (C.map (atLine N a)).toFinset
  have ht : #T ≤ C.length := by simpa [T] using List.toFinset_card_le (C.map (atLine N a))
  have bd : N - C.length ≤ #(axis N \ T) := by
    have := le_card_sdiff T (axis N)
    rw [card_axis] at this
    omega
  obtain ⟨D,sub,count⟩ := exists_subset_card_eq bd
  refine ⟨D,fun _ m => (mem_sdiff.mp (sub m)).1,count,?_⟩
  intro q hq m
  exact (mem_sdiff.mp (sub m)).2 (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,rfl⟩))

/-- Clue residues may coincide. The surplus labels are dropped before forming the cell set. -/
theorem retain (ok : OrdinarySpec.Legal n C) (h : ℕ) :
    ∃ R : Keep, Balanced n C.length h R ∧ (cells (n+h) R).toList ⊆ Common.pool n C ∧
      ∀ a, IsAxis a → ∀ z ∈ indices n, z ∉ C.map (coord a) → (a,z) ∈ (labels R).toList := by
  obtain ⟨P,ps,pc,pa⟩ := choose (n+h) C plus
  obtain ⟨D,ds,dc,da⟩ := choose (n+h) C minus
  let R : Keep := fun a => match a with
    | row => free n C row
    | col => free n C col
    | plus => P
    | minus => D
  have len := OrdinarySpec.legal_length ok
  have sub (a : Kind) : free n C a ⊆ axis (n+h) := by
    intro z hz
    have := mem_axis.mp (mem_sdiff.mp hz).1
    exact mem_axis.mpr (by omega)
  refine ⟨R,⟨?_,?_⟩,?_,?_⟩
  · intro b
    cases b
    · exact sub row
    · exact sub col
    · exact ps
    · exact ds
  · intro b
    cases b <;> simp only [R,size]
    · rw [count_free ok (Or.inl rfl)]; omega
    · rw [count_free ok (Or.inr rfl)]; omega
    · rw [pc]; omega
    · rw [dc]; omega
  · intro p hp
    have m := mem_toList.mp hp
    have r : p.1 ∈ free n C row := kept m row
    have c : p.2 ∈ free n C col := kept m col
    obtain ⟨rx,ro⟩ := mem_sdiff.mp r
    obtain ⟨cx,co⟩ := mem_sdiff.mp c
    apply Common.available.mpr
    refine ⟨⟨List.mem_toFinset.mp rx,List.mem_toFinset.mp cx⟩,?_⟩
    intro q hq
    refine ⟨fun e => ro (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,e.symm⟩)),
      fun e => co (List.mem_toFinset.mpr (List.mem_map.mpr ⟨q,hq,e.symm⟩)),?_,?_⟩
    · intro e
      have eq : atLine (n+h) plus p = atLine (n+h) plus q := congrArg (fun v => v % ((n+h:ℕ):ℤ)) e
      exact pa q hq (eq ▸ kept m plus)
    · intro e
      have eq : atLine (n+h) minus p = atLine (n+h) minus q := congrArg (fun v => v % ((n+h:ℕ):ℤ)) e
      exact da q hq (eq ▸ kept m minus)
  · intro b ax z hz miss
    have fr : z ∈ free n C b := mem_sdiff.mpr ⟨List.mem_toFinset.mpr hz,
      fun m => miss (List.mem_toFinset.mp m)⟩
    apply mem_toList.mpr
    apply mem_labels.mpr
    rcases ax with rfl|rfl <;> exact fr

theorem padded (ok : OrdinarySpec.Legal n C) (odd : Odd ((n:ℤ)+h))
    (gap : 0 < (n:ℤ)-9*C.length - 5*h) :
    ∃ S Z u, Fractional n C S h Z u := by
  obtain ⟨R,bal,allowed,axes⟩ := retain ok h
  exact ⟨_,ordinary ok (nodup_toList _) allowed axes (data odd bal) (by omega) gap⟩

#print axioms retain
#print axioms padded
end Queens.Audit168
