import Queens.Bounds.Base100

namespace Queens.Route100

private theorem indices_len (n : Nat) : (indices n).length = n := by
  simp [indices]

private theorem indices_nodup (n : Nat) : (indices n).Nodup := by
  unfold indices
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_map.mpr
  exact List.nodup_iff_pairwise_ne.mp List.nodup_range |>.imp (fun h e => h (Int.ofNat.inj e))

private theorem missing {n : Nat} (L : List Int) (h : L.length < n) :
    ∃ x ∈ indices n, ∀ y ∈ L, x ≠ y := by
  classical
  apply Classical.byContradiction
  intro bad
  have sub : indices n ⊆ L := by
    intro x hx
    by_cases hxl : x ∈ L
    · exact hxl
    · exact (bad ⟨x,hx,fun y hy he => hxl (he ▸ hy)⟩).elim
  have := (indices_nodup n).length_le_of_subset sub
  rw [indices_len] at this
  omega

theorem gap {n : Nat} {Q : Clues} (_ok : Legal n Q) (short : Q.length < n) :
    ∃ r ∈ indices n, ∃ c ∈ indices n, Free r c Q := by
  obtain ⟨r,hr,hr'⟩ := missing (Q.map Prod.fst) (by simpa using short)
  obtain ⟨c,hc,hc'⟩ := missing (Q.map Prod.snd) (by simpa using short)
  refine ⟨r,hr,c,hc,?_⟩
  intro q hq
  exact ⟨hr' _ (List.mem_map_of_mem hq), hc' _ (List.mem_map_of_mem hq)⟩

private theorem sep_mem {Q : Clues} (h : Q.Pairwise Sep)
    {p q : Point} (hp : p ∈ Q) (hq : q ∈ Q) (ne : p ≠ q) : Sep p q := by
  induction Q with
  | nil => simp at hp
  | cons a l ih =>
    have hh := List.pairwise_cons.mp h
    rcases List.mem_cons.mp hp with hp | hp
    · subst p
      rcases List.mem_cons.mp hq with hq | hq
      · exact (ne hq.symm).elim
      · exact hh.1 _ hq
    · rcases List.mem_cons.mp hq with hq | hq
      · subst q
        exact flip (hh.1 _ hp)
      · exact ih hh.2 hp hq

private theorem rows_nodup {Q : Clues} (h : Q.Pairwise Sep) :
    (Q.map Prod.fst).Nodup := by
  apply List.nodup_iff_pairwise_ne.mpr
  apply List.pairwise_map.mpr
  exact h.imp (fun h => h.1)

private theorem row_exists {n : Nat} {Q : Clues} (ok : Legal n Q)
    (long : n ≤ Q.length) {r : Int} (hr : r ∈ indices n) :
    ∃ c : Int, (r,c) ∈ Q := by
  classical
  apply Classical.byContradiction
  intro no
  have nr : r ∉ Q.map Prod.fst := by
    intro h
    obtain ⟨p,hp,he⟩ := List.mem_map.mp h
    have ep : p = (r,p.2) := by cases p; simp_all
    exact no ⟨p.2, ep ▸ hp⟩
  have nd : (r :: Q.map Prod.fst).Nodup :=
    List.nodup_cons.mpr ⟨nr,rows_nodup ok.2⟩
  have sub : (r :: Q.map Prod.fst) ⊆ indices n := by
    intro x hx
    rcases List.mem_cons.mp hx with hx | hx
    · exact hx ▸ hr
    · obtain ⟨p,hp,he⟩ := List.mem_map.mp hx
      exact he ▸ (ok.1 p hp).1
  have hh := nd.length_le_of_subset sub
  simp only [List.length_cons, List.length_map, indices_len] at hh
  omega

theorem done {n : Nat} {Q C : Clues} (ok : Legal n Q)
    (long : n ≤ Q.length) (sub : C ⊆ Q) : ∃ f, Completes n C f := by
  classical
  let f : Board := fun r => if h : ∃ c : Int, (r,c) ∈ Q then h.choose else 0
  have mem (r : Int) (hr : r ∈ indices n) : (r,f r) ∈ Q := by
    have h := row_exists ok long hr
    simpa [f, h] using h.choose_spec
  refine ⟨f, ?_, ?_⟩
  · constructor
    · intro r hr hr'
      exact mem_indices.mp (ok.1 _ (mem r (mem_indices.mpr ⟨hr,hr'⟩))).2
    · intro r s hr hr' hs hs' ne
      have hp := mem r (mem_indices.mpr ⟨hr,hr'⟩)
      have hq := mem s (mem_indices.mpr ⟨hs,hs'⟩)
      have hn : (r,f r) ≠ (s,f s) := by intro e; exact ne (congrArg Prod.fst e)
      exact (sep_mem ok.2 hp hq hn).2
  · intro p hp
    have hp' := sub hp
    have hb := (ok.1 p hp').1
    have hpr := mem p.1 hb
    have eq : (p.1, f p.1) = p := by
      apply Classical.byContradiction
      intro h
      have hs := sep_mem ok.2 hpr hp' h
      exact hs.1 rfl
    exact ⟨(mem_indices.mp hb).1,(mem_indices.mp hb).2,congrArg Prod.snd eq⟩

#print axioms gap
#print axioms done

end Queens.Route100
