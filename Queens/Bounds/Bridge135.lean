import Queens.Bounds.Rounding.Final
import Queens.Bounds.Finish100

/-! The rounded set is indexed by ranks among the unpinned rows and columns.
Restore physical coordinates, include the pins, and derive Queens.Completes. -/
namespace Queens.Audit135

open Route100
open SparseOrderDelete (onBoard independent rows cols residual residual_mem residual_axis free_axes)
open SparseOrderPhysical (coords)

variable {n : Nat} {C : Clues}

theorem pins_iff : Legal n C ↔ onBoard n C ∧ independent C := by
  constructor
  · intro h
    exact ⟨fun p hp => ⟨mem_indices.mp (h.1 p hp).1, mem_indices.mp (h.1 p hp).2⟩, h.2⟩
  · rintro ⟨h,s⟩
    exact ⟨fun p hp => ⟨mem_indices.mpr (h p hp).1, mem_indices.mpr (h p hp).2⟩, s⟩

private theorem coord_range (ax : Point → Int)
    (unique : (C.map ax).Nodup) (inside : ∀ p ∈ C, ax p ∈ indices n)
    (i : Fin (n - C.length)) :
    coords (residual n (C.map ax)) i ∈ indices n := by
  have h := (residual_axis n (C.map ax) unique (by
    intro v hv
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hv
    exact mem_indices.mp (inside p hp))).1
  have b : i.val < (residual n (C.map ax)).length := by rw [h,List.length_map]; exact i.isLt
  have m : coords (residual n (C.map ax)) i ∈ residual n (C.map ax) := by
    simp [coords,List.getElem?_eq_getElem b]
  obtain ⟨lo,hi,_⟩ := (residual_mem _ _ _).mp m
  exact mem_indices.mpr ⟨lo,hi⟩

/-- No size or density restriction is needed to convert a complete residual packing. -/
theorem assemble (h : Legal n C)
    (Q : Finset (Fin (n - C.length) × Fin (n - C.length)))
    (count : Q.card = n - C.length)
    (avoid : ∀ e ∈ Q, SparseOrderDelete.Legal C (rows n C e.1) (cols n C e.2))
    (apart : ∀ e ∈ Q, ∀ f ∈ Q, e ≠ f → e.1 ≠ f.1 ∧ e.2 ≠ f.2 ∧
      rows n C e.1 + cols n C e.2 ≠ rows n C f.1 + cols n C f.2 ∧
      rows n C e.1 - cols n C e.2 ≠ rows n C f.1 - cols n C f.2) :
    ∃ f, Completes n C f := by
  let physical := fun e : Fin (n - C.length) × Fin (n - C.length) =>
    (rows n C e.1, cols n C e.2)
  obtain ⟨ok,safe⟩ := pins_iff.mp h
  obtain ⟨hr,hc,_⟩ := free_axes n C ok safe
  have ndR : (C.map Prod.fst).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact h.2.imp (fun z => z.1)
  have ndC : (C.map Prod.snd).Nodup := by
    rw [List.nodup_iff_pairwise_ne, List.pairwise_map]
    exact h.2.imp (fun z => z.2.1)
  have good : Legal n (Q.toList.map physical ++ C) := by
    constructor
    · intro p hp
      rcases List.mem_append.mp hp with m|m
      · obtain ⟨e,_,rfl⟩ := List.mem_map.mp m
        exact ⟨coord_range Prod.fst ndR (fun q hq => (h.1 q hq).1) e.1,
               coord_range Prod.snd ndC (fun q hq => (h.1 q hq).2) e.2⟩
      exact h.1 p m
    refine List.pairwise_append.mpr ⟨List.pairwise_map.mpr ?_,h.2,?_⟩
    · apply (List.nodup_iff_pairwise_ne.mp Q.nodup_toList).imp_of_mem
      intro e f he hf ne
      obtain ⟨nr,nc,u,v⟩ := apart e (Finset.mem_toList.mp he) f (Finset.mem_toList.mp hf) ne
      exact ⟨fun eq => nr (Fin.ext (hr.injective e.1.isLt f.1.isLt eq)),
             fun eq => nc (Fin.ext (hc.injective e.2.isLt f.2.isLt eq)),u,v⟩
    · intro p hp q hq
      obtain ⟨e,he,rfl⟩ := List.mem_map.mp hp
      exact avoid e (Finset.mem_toList.mp he) q hq
  apply Route100.done good
  · rw [List.length_append,List.length_map,Finset.length_toList,count]
    omega
  · exact fun _ hp => List.mem_append_right _ hp

theorem ordinary_10168 : ∃ N : Nat, ∀ (n : Nat) (C : Clues), Legal n C →
    100000 * C.length ≤ 10168 * n → N ≤ n → ∃ f, Completes n C f := by
  obtain ⟨N,hN⟩ := Rounding.Final.every_placement_extends
  refine ⟨N,?_⟩
  intro n C h rate large
  obtain ⟨ok,safe⟩ := pins_iff.mp h
  obtain ⟨Q,c,a,b⟩ := hN n C ok safe rate large
  exact assemble h Q c a b

/-- Queens.Solution gives at most one queen per column. Count rows to obtain exactly one. -/
theorem column_cover {f : Board} (sol : Completes n C f) (c : Int) (hc : c ∈ indices n) :
    ∃! r : Int, r ∈ indices n ∧ f r = c := by
  have inj (r s : Int) (hr : r ∈ indices n) (hs : s ∈ indices n) (ne : r ≠ s) : f r ≠ f s :=
    (sol.1.2 r s (mem_indices.mp hr).1 (mem_indices.mp hr).2
      (mem_indices.mp hs).1 (mem_indices.mp hs).2 ne).1
  have nd : (indices n).Pairwise (· ≠ ·) := by
    unfold indices
    apply List.pairwise_map.mpr
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp
      (fun h e => h (Int.ofNat.inj e))
  have mem : c ∈ (indices n).map f := by
    apply Classical.byContradiction
    intro absent
    have nodup : (c :: (indices n).map f).Nodup :=
      List.nodup_cons.mpr ⟨absent,List.nodup_iff_pairwise_ne.mpr
        (List.pairwise_map.mpr (nd.imp_of_mem (fun {a b} => inj a b)))⟩
    have subset : (c :: (indices n).map f) ⊆ indices n := by
      intro y hy
      rcases List.mem_cons.mp hy with e|m
      · exact e ▸ hc
      obtain ⟨r,hr,rfl⟩ := List.mem_map.mp m
      exact mem_indices.mpr (sol.1.1 r (mem_indices.mp hr).1 (mem_indices.mp hr).2)
    have len := nodup.length_le_of_subset subset
    rw [List.length_cons,List.length_map] at len
    omega
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  exact ⟨r,⟨hr,eq⟩,fun s hs => Classical.byContradiction fun ne =>
    inj s r hs.1 hr ne (hs.2.trans eq.symm)⟩

theorem full_10168 : ∃ N : Nat, ∀ (n : Nat) (C : Clues), Legal n C →
    100000 * C.length ≤ 10168 * n → N ≤ n →
    ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : Int, r ∈ indices n ∧ f r = c := by
  obtain ⟨N,hN⟩ := ordinary_10168
  refine ⟨N,?_⟩
  intro n C ok rate large
  obtain ⟨f,h⟩ := hN n C ok rate large
  exact ⟨f,h,column_cover h⟩

#print axioms pins_iff
#print axioms assemble
#print axioms ordinary_10168
#print axioms column_cover
#print axioms full_10168
end Queens.Audit135
