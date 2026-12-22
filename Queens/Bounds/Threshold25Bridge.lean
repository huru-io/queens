import Queens.Bounds.Threshold25

namespace Queens.Threshold25Bridge
open Residual Threshold25

variable {n k : Nat} {pins : Clues}

/-- A list shorter than a side cannot contain the whole side. -/
theorem fresh {blocked : List Int} (short : blocked.length < n) :
    ∃ x ∈ indices n, x ∉ blocked := by
  have nd : (indices n).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp (fun h e => h (by omega)))
  apply Classical.byContradiction
  intro fail
  have sub : indices n ⊆ blocked := by
    intro x hx
    exact Classical.byContradiction (fun absent => fail ⟨x,hx,absent⟩)
  have bound := nd.length_le_of_subset sub
  simp only [indices,List.length_map,List.length_range] at bound
  omega

/-- Each queen blocks at most three columns on a row distinct from its own. -/
theorem available (r : Int) (room : 3 * pins.length < n) :
    ∃ c ∈ indices n, ∀ p ∈ pins, Safe r c p.1 p.2 := by
  let blocked := pins.map Prod.snd ++
    (pins.map fun p => p.1+p.2-r) ++ (pins.map fun p => r-p.1+p.2)
  have short : blocked.length < n := by
    simp only [blocked,List.length_append,List.length_map]
    omega
  obtain ⟨c,hc,free⟩ := fresh short
  refine ⟨c,hc,?_⟩
  intro p hp
  simp only [blocked,List.mem_append,List.mem_map] at free
  exact ⟨fun e => free (.inl (.inl ⟨p,hp,e.symm⟩)),
    fun e => free (.inl (.inr ⟨p,hp,by omega⟩)),
    fun e => free (.inr ⟨p,hp,by omega⟩)⟩

theorem add_one (valid : Valid n pins) (distinct : (pins.map Prod.fst).Nodup)
    (room : 3*pins.length < n) :
    ∃ p, Valid n (p :: pins) ∧ ((p :: pins).map Prod.fst).Nodup := by
  obtain ⟨r,hr,unused⟩ := fresh (n:=n) (blocked:=pins.map Prod.fst) (by simp; omega)
  obtain ⟨c,hc,safe⟩ := available r room
  refine ⟨(r,c),⟨?_,?_⟩,List.nodup_cons.mpr ⟨unused,distinct⟩⟩
  · intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨hr,hc,by simp⟩
    · obtain ⟨x,y,lookup⟩ := valid.1 p hp
      have ne : p.1 ≠ r := fun e => unused (List.mem_map.mpr ⟨p,hp,e⟩)
      exact ⟨x,y,by simp [List.lookup,beq_eq_false_iff_ne.mpr ne,lookup]⟩
  · intro p hp q hq ne
    rcases List.mem_cons.mp hp with rfl|hp <;> rcases List.mem_cons.mp hq with rfl|hq
    · exact False.elim (ne rfl)
    · exact safe q hq
    · have h := safe p hp
      exact ⟨Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2⟩
    · exact valid.2 p hp q hq ne

theorem pad (room : 3*k ≤ n+2)
    (valid : Valid n pins) (distinct : (pins.map Prod.fst).Nodup) (short : pins.length ≤ k) :
    ∃ qs : Clues, pins ⊆ qs ∧ Valid n qs ∧ (qs.map Prod.fst).Nodup ∧ qs.length = k := by
  suffices h : ∀ d : Nat, pins.length + d = k →
      ∃ qs : Clues, pins ⊆ qs ∧ Valid n qs ∧ (qs.map Prod.fst).Nodup ∧ qs.length = k from
    h (k - pins.length) (by omega)
  intro d
  induction d generalizing pins with
  | zero =>
    intro eq
    exact ⟨pins,List.Subset.refl pins,valid,distinct,by omega⟩
  | succ d ih =>
    intro eq
    obtain ⟨p,legal,unique⟩ := add_one valid distinct (by omega)
    obtain ⟨qs,sub,h⟩ := ih legal unique (by simp; omega) (by simp; omega)
    exact ⟨qs,fun _ hx => sub (List.mem_cons_of_mem _ hx),h⟩

def Exact (n k : Nat) : Prop :=
  ∀ pins : Clues, Valid n pins → (pins.map Prod.fst).Nodup → pins.length = k →
    ∃ f, Completes n pins f

theorem exact_iff (room : 3*k ≤ n+2) : Exact n k ↔ Guaranteed n k := by
  constructor
  · intro all pins valid distinct short
    obtain ⟨qs,sub,legal,unique,size⟩ := pad room valid distinct short
    obtain ⟨f,sol,hits⟩ := all qs legal unique size
    exact ⟨f,sol,fun p hp => hits p (sub hp)⟩
  · exact fun g pins valid nd eq => g pins valid nd (Nat.le_of_eq eq)

theorem bridge25 : Exact 25 5 ↔ Guaranteed 25 5 := exact_iff (by decide)

theorem threshold25 (five : Exact 25 5) :
    ∀ k, Guaranteed 25 k ↔ k ≤ 5 := by
  intro k
  refine ⟨upper_bound (Or.inl rfl),?_⟩
  intro small pins legal distinct size
  exact bridge25.mp five pins legal distinct (Nat.le_trans size small)

#print axioms available
#print axioms add_one
#print axioms pad
#print axioms exact_iff
#print axioms bridge25
#print axioms threshold25

end Queens.Threshold25Bridge
