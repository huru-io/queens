import Queens.Bounds.Audit168.Limit

/-! Transport a normalized real plan on physical point coordinates to the ranked frame.
No integrality or strict positivity assumption on the individual cell weights. -/
namespace Queens.Real168
open Finset Torus21 Torus21.Kind Audit168
open Audit159 (Input)
open Rounding (Cell)
noncomputable section

variable {b : Input} {S : Finset Point}

theorem covered (allowed : S.toList ⊆ Common.pool b.n b.pins) :
    S ⊆ b.E.image (decode b) := by
  rintro ⟨r,c⟩ hq
  obtain ⟨⟨hr,hc⟩,safe⟩ := Common.available.mp (allowed (mem_toList.mpr hq))
  have ro : r ∉ b.pins.map Prod.fst := by
    intro m
    obtain ⟨p,hp,e⟩ := List.mem_map.mp m
    exact (safe p hp).1 e.symm
  have co : c ∉ b.pins.map Prod.snd := by
    intro m
    obtain ⟨p,hp,e⟩ := List.mem_map.mp m
    exact (safe p hp).2.1 e.symm
  obtain ⟨i,ri⟩ := (row_index b r).mpr ⟨hr,ro⟩
  obtain ⟨j,cj⟩ := (col_index b c).mpr ⟨hc,co⟩
  refine mem_image.mpr ⟨(i,j),mem_filter.mpr ⟨mem_univ _,?_⟩,Prod.ext ri cj⟩
  change SparseOrderDelete.Legal b.pins (b.r i) (b.c j)
  rw [ri,cj]
  exact safe

def extend (b : Input) (S : Finset Point) (u : Point → ℝ) (e : Cell b.m) : ℝ :=
  if decode b e ∈ S then u (decode b e) else 0

theorem transported (allowed : S.toList ⊆ Common.pool b.n b.pins) (u : Point → ℝ)
    (P : Cell b.m → Prop) [DecidablePred P] (a : Kind) (z : ℤ)
    (same : ∀ e, P e ↔ coord a (decode b e) = z) :
    ∑ e ∈ b.E.filter P, extend b S u e =
      ∑ p ∈ S.filter (fun p => coord a p = z), u p := by
  let f : Point → ℝ := fun p => if p ∈ S then u p else 0
  let D : Point → Prop := fun p => coord a p = z
  let _ : DecidablePred D := fun p => inferInstanceAs (Decidable (coord a p = z))
  change ∑ e ∈ b.E.filter P, f (decode b e) = _
  calc
    _ = ∑ p ∈ (b.E.image (decode b)).filter D, f p := by
      rw [sum_filter,sum_filter,sum_image (unique_decode b).injOn]
      exact sum_congr rfl fun e _ => if_congr (same e) rfl rfl
    _ = ∑ p ∈ S.filter D, f p := by
      symm
      apply sum_subset (filter_subset_filter _ (covered allowed))
      intro p hp hn
      have miss : p ∉ S := fun m => hn (mem_filter.mpr ⟨m,(mem_filter.mp hp).2⟩)
      simp [f,miss]
    _ = _ := sum_congr rfl fun _ hp => ite_eq_left (mem_filter.mp hp).1

theorem realPlan (allowed : S.toList ⊆ Common.pool b.n b.pins) (σ U : ℝ) (hU : 0 ≤ U)
    (u : Point → ℝ)
    (peak : ∀ p ∈ S, 0 ≤ u p ∧ u p ≤ U / b.m)
    (axes : ∀ a, IsAxis a → ∀ z ∈ indices b.n, z ∉ b.pins.map (coord a) →
      ∑ p ∈ S.filter (fun p => coord a p = z), u p = 1)
    (diags : ∀ a, a = plus ∨ a = minus → ∀ z : ℤ,
      ∑ p ∈ S.filter (fun p => coord a p = z), u p ≤ 1 - σ) :
    Nonempty (Audit159.Plan b.frame b.E σ U) := by
  refine ⟨⟨extend b S u,?_,?_,?_,?_,?_⟩⟩
  · intro e _
    unfold extend
    split
    · exact peak _ (by assumption)
    · exact ⟨le_rfl,by positivity⟩
  · intro i
    obtain ⟨hi,free⟩ := (row_index b (b.r i)).mp ⟨i,rfl⟩
    rw [transported allowed u (fun e => e.1 = i) row (b.r i) (fun _ => b.frame.r_inj.eq_iff.symm)]
    exact axes row (Or.inl rfl) _ hi free
  · intro j
    obtain ⟨hj,free⟩ := (col_index b (b.c j)).mp ⟨j,rfl⟩
    rw [transported allowed u (fun e => e.2 = j) col (b.c j) (fun _ => b.frame.c_inj.eq_iff.symm)]
    exact axes col (Or.inr rfl) _ hj free
  · intro d
    rw [transported allowed u (fun e => b.frame.sm e = d) plus d (fun _ => Iff.rfl)]
    exact diags plus (Or.inl rfl) d
  · intro d
    rw [transported allowed u (fun e => b.frame.df e = d) minus d (fun _ => Iff.rfl)]
    exact diags minus (Or.inr rfl) d

#print axioms covered
#print axioms transported
#print axioms realPlan
end
end Queens.Real168
