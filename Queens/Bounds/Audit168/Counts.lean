import Queens.Bounds.Audit168.Geometry

namespace Queens.Audit168
open Torus21 Torus21.Kind Finset

abbrev Keep := Kind → Finset ℤ
def cells (N : ℕ) (R : Keep) := (grid N).filter fun p =>
  atLine N row p ∈ R row ∧ atLine N col p ∈ R col ∧
  atLine N plus p ∈ R plus ∧ atLine N minus p ∈ R minus

def slice (N : ℕ) (R : Keep) (a : Kind) (z : ℤ) :=
  (cells N R).filter fun p => atLine N a p = z

def missing (N : ℕ) (R : Keep) (a : Kind) (z : ℤ) (b : Kind) :=
  (line N a z).filter fun p => atLine N b p ∉ R b

variable {N n k h : ℕ} {p q : Point} {a b : Kind} {z w : ℤ} {R : Keep}

theorem kept (hp : p ∈ cells N R) (a : Kind) : atLine N a p ∈ R a := by
  obtain ⟨_,hr,hc,hs,hd⟩ := mem_filter.mp hp
  cases a <;> assumption

theorem losses (N : ℕ) (R : Keep) (a : Kind) (z : ℤ) :
    #(line N a z) ≤ #(slice N R a z) + #(missing N R a z row) + #(missing N R a z col) +
      #(missing N R a z plus) + #(missing N R a z minus) := by
  let S := slice N R a z
  let B := missing N R a z
  have sub : line N a z ⊆ S ∪ B row ∪ B col ∪ B plus ∪ B minus := by
    intro p hp
    obtain ⟨hg,he⟩ := mem_filter.mp hp
    simp only [mem_union]
    by_cases r : atLine N row p ∈ R row
    · by_cases c : atLine N col p ∈ R col
      · by_cases s : atLine N plus p ∈ R plus
        · by_cases d : atLine N minus p ∈ R minus
          · exact .inl (.inl (.inl (.inl (mem_filter.mpr ⟨mem_filter.mpr ⟨hg,r,c,s,d⟩,he⟩))))
          · exact .inr (mem_filter.mpr ⟨hp,d⟩)
        · exact .inl (.inr (mem_filter.mpr ⟨hp,s⟩))
      · exact .inl (.inl (.inr (mem_filter.mpr ⟨hp,c⟩)))
    · exact .inl (.inl (.inl (.inr (mem_filter.mpr ⟨hp,r⟩))))
  have l := card_le_card sub
  have l1 := card_union_le S (B row)
  have l2 := card_union_le (S ∪ B row) (B col)
  have l3 := card_union_le (S ∪ B row ∪ B col) (B plus)
  have l4 := card_union_le (S ∪ B row ∪ B col ∪ B plus) (B minus)
  change _ ≤ #S + #(B row) + #(B col) + #(B plus) + #(B minus)
  omega

theorem own (N : ℕ) (hz : z ∈ R a) : #(missing N R a z a) = 0 := by
  apply card_eq_zero.mpr
  apply eq_empty_of_forall_notMem
  intro p hp
  obtain ⟨h,ne⟩ := mem_filter.mp hp
  exact ne ((mem_filter.mp h).2.symm ▸ hz)

theorem lost (odd : Odd (N : ℤ)) (hz : z ∈ R a) (b : Kind) (sub : R b ⊆ axis N) :
    #(missing N R a z b) ≤ N - #(R b) := by
  by_cases ne : a = b
  · subst b; rw [own N hz]; omega
  conv_rhs => rw [← card_axis N, ← card_sdiff_of_subset sub]
  refine card_le_card_of_injOn (atLine N b) ?_ ?_
  · intro p hp
    obtain ⟨h,miss⟩ := mem_filter.mp hp
    exact mem_sdiff.mpr ⟨inside (mem_filter.mp h).1 b,miss⟩
  · intro p hp q hq eq
    obtain ⟨pg,pe⟩ := mem_filter.mp (mem_filter.mp hp).1
    obtain ⟨qg,qe⟩ := mem_filter.mp (mem_filter.mp hq).1
    exact separate odd pg qg ne (pe.trans qe.symm) eq

theorem cap (odd : Odd (N : ℤ)) (ne : a ≠ b) :
    #(slice N R a z) ≤ #(R b) := by
  refine card_le_card_of_injOn (atLine N b) ?_ ?_
  · exact fun _ hp => kept (mem_filter.mp hp).1 b
  · intro p hp q hq eq
    obtain ⟨pg,pe⟩ := mem_filter.mp hp
    obtain ⟨qg,qe⟩ := mem_filter.mp hq
    exact separate odd (mem_filter.mp pg).1 (mem_filter.mp qg).1 ne (pe.trans qe.symm) eq

structure Balanced (n k h : ℕ) (R : Keep) : Prop where
  sub : ∀ b, R b ⊆ axis (n+h)
  size : ∀ b, (#(R b) : ℤ) = Torus21.size ((n:ℤ)-k) ((n:ℤ)-k+h) b

theorem degree (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R) (hz : z ∈ R a) :
    lower ((n:ℤ)-k) k h a ≤ (#(slice (n+h) R a z) : ℤ) ∧
    (#(slice (n+h) R a z) : ℤ) ≤ (n:ℤ)-k := by
  have o : Odd ((↑(n+h : ℕ)):ℤ) := by simpa using odd
  have sr := bal.size row
  have sc := bal.size col
  have ss := bal.size plus
  have sd := bal.size minus
  simp only [size] at sr sc ss sd
  constructor
  · have whole := (full (bal.sub a hz) a).trans (losses (n+h) R a z)
    have r := lost o hz row (bal.sub row)
    have c := lost o hz col (bal.sub col)
    have s := lost o hz plus (bal.sub plus)
    have d := lost o hz minus (bal.sub minus)
    have v := own (n+h) hz
    cases a <;> simp only [lower] <;> omega
  · by_cases hr : a = row
    · have u := cap (R := R) (z := z) o (show a ≠ col by simp [hr])
      omega
    · have u := cap (R := R) (z := z) o hr
      omega

#print axioms degree
end Queens.Audit168
