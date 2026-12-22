import Queens.Bounds.Audit168.Counts

namespace Queens.Audit168
open Torus21 Torus21.Kind Finset TorusBox15

def labels (R : Keep) : Finset Label :=
  (R row).image (Prod.mk row) ∪ (R col).image (Prod.mk col) ∪
  (R plus).image (Prod.mk plus) ∪ (R minus).image (Prod.mk minus)

variable {R : Keep} {a b : Kind} {z w : ℤ} {N n k h : ℕ}

@[simp] theorem mem_labels : (a,z) ∈ labels R ↔ z ∈ R a := by
  cases a <;> simp [labels]

theorem count_marks (R : Keep) (a : Kind) :
    total (labels R).toList (mark Prod.fst a) = (#(R a) : ℤ) := by
  have e : (labels R).filter (fun j => j.1 = a) = (R a).image (Prod.mk a) := by
    ext ⟨b,x⟩
    simp only [mem_filter,mem_labels,mem_image,Prod.mk.injEq]
    constructor
    · rintro ⟨m,rfl⟩; exact ⟨x,m,rfl,rfl⟩
    · rintro ⟨y,m,rfl,rfl⟩; exact ⟨m,rfl⟩
  unfold total mark
  rw [sum_map_toList, ← sum_filter, e, sum_const, card_image_of_injective _ (by
    intro i j eq; exact congrArg Prod.snd eq)]
  simp

theorem unique (N : ℕ) {p : Point} (hp : p ∈ cells N R) (a : Kind) :
    TorusBridge16.cell (labels R).toList (hits N) (mark Prod.fst a) p = 1 := by
  unfold TorusBridge16.cell dot total
  rw [sum_map_toList, sum_eq_single_of_mem (a,atLine N a p) (mem_labels.mpr (kept hp a))]
  · simp [mark,hits,atLine]
  · rintro ⟨b,t⟩ _ ne
    by_cases e : b = a
    · subst b
      have h : atLine N a p ≠ t := fun he => ne (by rw [he])
      unfold atLine at h; simp [mark,hits,h]
    · simp [mark,e]

theorem incident (N : ℕ) (R : Keep) (a : Kind) (z : ℤ) :
    total (cells N R).toList (hits N (a,z)) = (#(slice N R a z) : ℤ) := by
  unfold total
  rw [sum_map_toList]
  change (∑ p ∈ cells N R, if atLine N a p = z then (1:ℤ) else 0) = _
  rw [← sum_filter]
  simp [slice]

theorem together (odd : Odd (N:ℤ)) (R : Keep) (a b : Kind) (z w : ℤ) (ne : (a,z) ≠ (b,w)) :
    dot (cells N R).toList (hits N (a,z)) (hits N (b,w)) ≤ cross Prod.fst a (b,w) := by
  let D := (slice N R a z).filter (fun p => atLine N b p = w)
  have eq : dot (cells N R).toList (hits N (a,z)) (hits N (b,w)) = (#D:ℤ) := by
    unfold dot total
    rw [sum_map_toList]
    change (∑ p ∈ cells N R, (if atLine N a p = z then (1:ℤ) else 0) *
      (if atLine N b p = w then 1 else 0)) = _
    simp only [ite_mul,one_mul,zero_mul]
    rw [← sum_filter,← sum_filter]
    simp [D,slice]
  rw [eq]
  by_cases e : a = b
  · subst b
    have t : D = ∅ := by
      apply eq_empty_of_forall_notMem
      intro p hp
      obtain ⟨m,v⟩ := mem_filter.mp hp
      exact ne (by rw [← v, (mem_filter.mp m).2])
    simp [t,cross,mark]
  · have c : #D ≤ 1 := by
      apply card_le_one.mpr
      intro p hp q hq
      obtain ⟨s,u⟩ := mem_filter.mp hp
      obtain ⟨t,v⟩ := mem_filter.mp hq
      obtain ⟨g,m⟩ := mem_filter.mp s
      obtain ⟨g',m'⟩ := mem_filter.mp t
      exact separate odd (mem_filter.mp g).1 (mem_filter.mp g').1 e
        (m.trans m'.symm) (u.trans v.symm)
    simp [cross,mark,Ne.symm e]
    omega

theorem data (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R) :
    Data (cells (n+h) R).toList (labels R).toList (hits ((n:ℤ)+h)) Prod.fst n k h := by
  rw [← Nat.cast_add]
  constructor
  · exact nodup_toList _
  · intro j _ p _; unfold hits; split <;> simp
  · intro a; rw [count_marks]; exact bal.size a
  · intro p hp a; exact unique _ (mem_toList.mp hp) a
  · rintro ⟨a,z⟩ _ ⟨b,w⟩ _ ne
    exact together (by simpa using odd) R a b z w ne
  · rintro ⟨a,z⟩ hz
    rw [incident]
    exact degree odd bal (mem_labels.mp (mem_toList.mp hz))

#print axioms data
end Queens.Audit168
