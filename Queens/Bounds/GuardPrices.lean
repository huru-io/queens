import Queens.Bounds.AffineJoin
import Queens.Bounds.LineWeightNo
import Queens.Bounds.Residual

namespace Queens.GuardPrices
open Queens.AffineJoin Queens.AffineJoin.Ordinary Queens.BranchAffine Queens.Residual

abbrev Label := Option BranchAffine.Cell
abbrev Systems := Store Label Affine
abbrev Square := LineWeightNo.Cell

def freeCols (n : Nat) (pins : Clues) :=
  (indices n).filter fun c => pins.all fun p => decide (c ≠ p.2)

def square (r c : Int) : Square := (r.toNat,c.toNat)

def placement (n : Nat) (pins : Clues) (f : Board) :=
  (rows n pins).map fun r => square r (f r)

variable {n : Nat} {pins : Clues} {f : Board} {s t : Systems} {guard : Label}

private theorem indices_distinct (n : Nat) : (indices n).Nodup :=
  List.pairwise_map.mpr (List.nodup_range.imp (fun h e => h (by omega)))

private theorem image_nd {A : Type} (sol : Completes n pins f) (axis : Square → A)
    (inj : ∀ r c u d : Int, 0 ≤ r → 0 ≤ c → 0 ≤ u → 0 ≤ d →
      r ≠ u → Safe r c u d → axis (square r c) ≠ axis (square u d)) :
    ((placement n pins f).map axis).Nodup := by
  have nd : (rows n pins).Nodup := (indices_distinct n).sublist List.filter_sublist
  rw [placement,List.map_map]
  apply List.pairwise_map.mpr
  apply nd.imp_of_mem
  intro r u hr hu ne
  obtain ⟨lr,ur⟩ := mem_indices.mp (mem_rows.mp hr).1
  obtain ⟨lu,uu⟩ := mem_indices.mp (mem_rows.mp hu).1
  exact inj _ _ _ _ lr (sol.1.1 _ lr ur).1 lu (sol.1.1 _ lu uu).1 ne
    (sol.1.2 r u lr ur lu uu ne)

private theorem col_perm (sol : Completes n pins f) :
    ((rows n pins).map f).Perm (freeCols n pins) := by
  have nd : (rows n pins).Nodup := (indices_distinct n).sublist List.filter_sublist
  have unique : ((rows n pins).map f).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro r u hr hu ne
    exact ((restrict_completion sol).2.2 ⟨r,hr⟩ ⟨u,hu⟩ ne).1
  have cols : (freeCols n pins).Nodup := (indices_distinct n).sublist List.filter_sublist
  apply (List.perm_ext_iff_of_nodup unique cols).mpr
  intro c
  constructor
  · intro hit
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
    have can : f r ∈ candidates n pins r := (restrict_completion sol).2.1 ⟨r,hr⟩
    obtain ⟨bounds,avoids⟩ := mem_candidates.mp can
    exact List.mem_filter.mpr ⟨bounds,List.all_eq_true.mpr fun p hp =>
      decide_eq_true (avoids p hp).1⟩
  · intro hit
    obtain ⟨bounds,free⟩ := List.mem_filter.mp hit
    obtain ⟨e,he,chosen⟩ := column_cover (guard := fun _ => True) bounds f sol trivial
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp he
    change f r = c at chosen
    refine List.mem_map.mpr ⟨r,mem_rows.mpr ⟨hr,?_⟩,chosen⟩
    cases lookup : pins.lookup r with
    | none => rfl
    | some d =>
      have pin : (r,d) ∈ pins := by
        obtain ⟨l,m,eq,_⟩ := List.lookup_eq_some_iff.mp lookup
        rw [eq]
        simp
      have ne : c ≠ d := of_decide_eq_true (List.all_eq_true.mp free (r,d) pin)
      exact False.elim (ne (chosen.symm.trans (sol.2 _ pin).2.2))

private theorem complete_list {A : Type} [DecidableEq A] {used all : List A}
    (nd : used.Nodup) (sub : used ⊆ all) :
    ∃ rest, (used ++ rest).Perm all := by
  induction used generalizing all with
  | nil => exact ⟨all,by simp⟩
  | cons a used ih =>
    obtain ⟨absent,tail⟩ := List.nodup_cons.mp nd
    have hit : a ∈ all := sub (by simp)
    have smaller : used ⊆ all.erase a := by
      intro b hb
      have ne : b ≠ a := fun e => absent (e ▸ hb)
      exact (List.mem_erase_of_ne ne).mpr (sub (List.mem_cons_of_mem _ hb))
    obtain ⟨rest,perm⟩ := ih tail smaller
    exact ⟨rest,(List.Perm.cons a perm).trans (List.perm_cons_erase hit).symm⟩

theorem uses_lines (sol : Completes n pins f) (mask : Square → Prop)
    (kept : ∀ p ∈ placement n pins f, mask p)
    (sums : List Nat) (diffs : List Int)
    (labels : ∀ p, mask p → LineWeightNo.up p ∈ sums ∧ LineWeightNo.down p ∈ diffs) :
    LineWeightNo.UsesLines (placement n pins f)
      ((rows n pins).map Int.toNat) ((freeCols n pins).map Int.toNat) sums diffs := by
  constructor
  · simp [placement,square,List.map_map,Function.comp_def]
  · simpa only [placement,square,List.map_map,Function.comp_def] using
      (col_perm sol).map Int.toNat
  · apply complete_list (image_nd sol LineWeightNo.up ?_)
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (labels p (kept p hp)).1
    · intro r c u d lr lc lu ld ne safe
      simp only [square,LineWeightNo.up]
      unfold Safe at safe
      omega
  · apply complete_list (image_nd sol LineWeightNo.down ?_)
    · intro a ha
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp ha
      exact (labels p (kept p hp)).2
    · intro r c u d lr lc lu ld ne safe
      simp only [square,LineWeightNo.down]
      unfold Safe at safe
      omega

abbrev ValidStore (n : Nat) (pins : Clues) (s : Systems) :=
  Sound Affine.eval (Completes n pins) active s

/-- A surviving joint assignment must obey the global system and both
conditional systems. Here a model need not itself be a completion. -/
def Joint (s : Systems) (i : Label) (e : BranchAffine.Cell) : Prop :=
  ∃ x, active i x ∧ active (some e) x ∧ Models Affine.eval (s none) x ∧
    Models Affine.eval (s i) x ∧ Models Affine.eval (s (some e)) x

def forbid (e : BranchAffine.Cell) : Affine := ⟨false,[e]⟩

theorem zero_deletes {e : BranchAffine.Cell} (known : s guard (forbid e)) :
    ¬Joint s guard e := by
  rintro ⟨x,_,on,_,model,_⟩
  have h := model _ known
  obtain ⟨r,c⟩ := e
  change x r = c at on
  simp [forbid,Affine.eval,parity,bit,on] at h

/-- A sound mask may also use independent pruning justified by a
separate proof that its starting domain contains all solution cells. -/
structure Cut (n : Nat) (pins : Clues) (s : Systems) (guard : Label) where
  initial : Int → Int → Prop
  initial_ok : ∀ x, Completes n pins x → ∀ r ∈ rows n pins, initial r (x r)
  mask : Square → Prop
  remove : ∀ r ∈ rows n pins, ∀ c ∈ candidates n pins r, initial r c →
    ¬mask (square r c) → ¬Joint s guard (r,c)
  sums : List Nat
  diffs : List Int
  labels : ∀ p, mask p → LineWeightNo.up p ∈ sums ∧ LineWeightNo.down p ∈ diffs
  price : LineWeightNo.Weights
  cell : ∀ p, mask p → 0 ≤ LineWeightNo.cost price p
  up : ∀ d, 0 ≤ price.sumDiag d
  down : ∀ d, 0 ≤ price.diffDiag d
  negative :
    LineWeightNo.total price.row ((rows n pins).map Int.toNat) +
    LineWeightNo.total price.col ((freeCols n pins).map Int.toNat) +
    LineWeightNo.total price.sumDiag sums + LineWeightNo.total price.diffDiag diffs < 0

theorem survives (valid : ValidStore n pins s) (cut : Cut n pins s guard)
    (sol : Completes n pins f) (on : active guard f) :
    ∀ p ∈ placement n pins f, cut.mask p := by
  intro p hp
  obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
  have allowed : f r ∈ candidates n pins r := (restrict_completion sol).2.1 ⟨r,hr⟩
  apply Classical.byContradiction
  intro gone
  exact cut.remove r hr (f r) allowed (cut.initial_ok f sol r hr) gone
    ⟨f,on,rfl,valid f sol none trivial,valid f sol guard on,valid f sol (some (r,f r)) rfl⟩

theorem reject (valid : ValidStore n pins s) (cut : Cut n pins s guard)
    (sol : Completes n pins f) : ¬active guard f := by
  intro on
  have keep := survives valid cut sol on
  exact LineWeightNo.excludes_placement cut.mask _ _ _ _ cut.price cut.cell cut.up cut.down
    cut.negative ⟨_,keep,uses_lines sol cut.mask keep _ _ cut.labels⟩

theorem root_no (valid : ValidStore n pins s) (cut : Cut n pins s none) :
    ¬∃ f, Completes n pins f := fun ⟨_,sol⟩ => reject valid cut sol trivial

/-- Add the rejected bit equation globally and to every conditional
system, and mark its own conditional system contradictory. -/
def feedback (s : Systems) (e : BranchAffine.Cell) : Systems :=
  fun i a => s i a ∨ a = forbid e ∨ (i = some e ∧ a = ⟨true,[]⟩)

theorem feedback_sound {e : BranchAffine.Cell} (valid : ValidStore n pins s)
    (cut : Cut n pins s (some e)) : ValidStore n pins (feedback s e) := by
  intro x sol i active_i a ha
  rcases ha with old | rfl | ⟨rfl,_⟩
  · exact valid x sol i active_i a old
  · have impossible := reject valid cut sol
    obtain ⟨r,c⟩ := e
    change ¬x r = c at impossible
    simp [forbid,Affine.eval,bit,parity,impossible]
  · exact False.elim (reject valid cut sol active_i)

inductive History (n : Nat) (pins : Clues) : Systems → Systems → Prop where
  | start (s : Systems) : History n pins s s
  | refine {s t u : Systems} {log : List Label} : History n pins s t →
      Run Affine.eval (Completes n pins) active t log u → History n pins s u
  | prune {s t : Systems} {e : BranchAffine.Cell} : History n pins s t →
      Cut n pins t (some e) → History n pins s (feedback t e)

theorem history_sound (valid : ValidStore n pins s) (h : History n pins s t) :
    ValidStore n pins t := by
  induction h with
  | start => exact valid
  | refine _ run ih => exact run_sound ih run
  | prune _ cut ih => exact feedback_sound ih cut

#print axioms uses_lines
#print axioms zero_deletes
#print axioms survives
#print axioms reject
#print axioms root_no
#print axioms feedback_sound
#print axioms history_sound
end Queens.GuardPrices
