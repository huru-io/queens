import Queens.Bounds.Bridge135
import Queens.Bounds.Upper15
import Queens.Bounds.UpperDraft

/-!
# Headline: both bounds of the paper, in one place

`lower` is the completion bound (Theorem 1.1 of the paper): for all large `n`,
every legal placement of at most `0.10168 n` queens extends to a full solution.

`upper` is the blocking bound (Theorem 1.2, decimal form): for every
`n ≥ 61 030 304` there is a legal placement of fewer than `0.211966 n` queens
with no ordinary completion and no rational fractional completion.

Both use the same notion of a legal placement, `Route100.Legal` (coordinates in
`[0, n)`, pairwise distinct rows, columns, sums and differences), and the same
notion of completion, `Queens.Completes`. The upper-bound files state legality as
`Residual.Valid` plus distinct rows; `legal_of_valid` converts it.
-/

namespace Queens.Headline

/-- **Lower bound.** Every legal placement of at most `0.10168 n` queens on an
`n × n` board extends to a full solution, for all `n ≥ N`. The solution `f` takes
every column exactly once. -/
theorem lower : ∃ N : Nat, ∀ (n : Nat) (C : Clues), Route100.Legal n C →
    100000 * C.length ≤ 10168 * n → N ≤ n →
    ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : Int, r ∈ indices n ∧ f r = c :=
  Audit135.full_10168

/-- The legality used by the upper-bound files implies `Route100.Legal`. -/
theorem legal_of_valid {n : Nat} {qs : Clues} (v : Residual.Valid n qs)
    (nd : (qs.map Prod.fst).Nodup) : Route100.Legal n qs := by
  refine ⟨fun p hp => ⟨(v.1 p hp).1, (v.1 p hp).2.1⟩, ?_⟩
  have rows : qs.Pairwise (fun a b => a.1 ≠ b.1) :=
    List.pairwise_map.mp (List.nodup_iff_pairwise_ne.mp nd)
  refine rows.imp_of_mem ?_
  intro a b ha hb hne
  have s := v.2 a ha b hb hne
  exact ⟨hne, s.1, s.2.1, s.2.2⟩

/-- **Upper bound, decimal form.** For every `n ≥ 61 030 304` some legal placement
of fewer than `0.211966 n` queens has no completion, not even a rational
fractional one. -/
theorem upper (n : Nat) (large : 61030304 ≤ n) : ∃ qs : Clues,
    Route100.Legal n qs ∧ 1000000 * qs.length < 211966 * n ∧
    (¬ ∃ f, Completes n qs f) ∧ ¬ ThresholdFractional.Fractional n qs := by
  obtain ⟨blk, size⟩ := Upper15.decimal large
  exact ⟨_, legal_of_valid blk.ordinary.1 blk.ordinary.2.1, size, blk.ordinary.2.2, blk.residual⟩

/-- **Both bounds.** -/
theorem bounds :
    (∃ N : Nat, ∀ (n : Nat) (C : Clues), Route100.Legal n C →
      100000 * C.length ≤ 10168 * n → N ≤ n → ∃ f, Completes n C f) ∧
    (∀ n : Nat, 61030304 ≤ n → ∃ qs : Clues, Route100.Legal n qs ∧
      1000000 * qs.length < 211966 * n ∧ ¬ ∃ f, Completes n qs f) := by
  refine ⟨?_, fun n hn => ?_⟩
  · obtain ⟨N, h⟩ := lower
    exact ⟨N, fun n C l r s => (h n C l r s).elim fun f hf => ⟨f, hf.1⟩⟩
  · obtain ⟨qs, l, s, no, _⟩ := upper n hn
    exact ⟨qs, l, s, no⟩

end Queens.Headline

#print axioms Queens.Headline.lower
#print axioms Queens.Headline.upper
#print axioms Queens.Headline.bounds
#print axioms Queens.UpperDraft.fractional_upper
#print axioms Queens.UpperDraft.decimal_upper
#print axioms Queens.ThresholdAssembly.sharp_upper
#print axioms Queens.Upper15.cannot_round_down
#print axioms Queens.Upper15.universal
#print axioms Queens.Rounding.Frame.complete
#print axioms Queens.Rounding.Frame.split
#print axioms Queens.Rounding.Lin.pack
#print axioms Queens.Rounding.Frame.round
#print axioms Queens.Rounding.Final.every_placement_extends
#print axioms Queens.Audit135.full_10168
