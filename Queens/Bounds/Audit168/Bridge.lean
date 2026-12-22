import Queens.Bounds.Audit168.Padding
import Queens.Bounds.Audit159.Ordinary

namespace Queens.Audit168
open Finset Torus21 Torus21.Kind TorusBox15
open Audit159 (Input)
open SparseOrderDelete (residual residual_axis residual_mem)
open SparseOrderPhysical (coords)
open Rounding (Cell)

variable {b : Input} {h Z : ℤ} {u : Point → ℤ} {S : Finset Point}

theorem valid (b : Input) : OrdinarySpec.Legal b.n b.pins :=
  OrdinarySpec.legal_iff.mpr b.valid

/-- Axis ranks and physical coordinates are interchangeable on free axes. -/
theorem index (b : Input) (f : Point → ℤ) (nd : (b.pins.map f).Nodup)
    (bound : ∀ p ∈ b.pins, f p ∈ indices b.n) (z : ℤ) :
    (∃ i : Fin b.m, coords (residual b.n (b.pins.map f)) i = z) ↔
    z ∈ indices b.n ∧ z ∉ b.pins.map f := by
  let l := residual b.n (b.pins.map f)
  have size : l.length = b.m := by
    have t := (residual_axis b.n (b.pins.map f) nd (by
      intro y hy
      obtain ⟨p,hp,rfl⟩ := List.mem_map.mp hy
      exact mem_indices.mp (bound p hp))).1
    rw [List.length_map] at t
    exact t
  have mem : z ∈ l ↔ z ∈ indices b.n ∧ z ∉ b.pins.map f := by
    rw [mem_indices, and_assoc]
    exact residual_mem _ _ _
  rw [← mem]
  constructor
  · rintro ⟨i,rfl⟩
    have hi : i.val < l.length := by rw [size]; exact i.isLt
    change coords l i ∈ l
    simp [coords,List.getElem?_eq_getElem hi]
  · intro hz
    obtain ⟨i,hi,e⟩ := List.mem_iff_getElem.mp hz
    refine ⟨⟨i,by omega⟩,?_⟩
    change coords l i = z
    simp [coords,List.getElem?_eq_getElem hi,e]

theorem row_index (b : Input) (z : ℤ) :
    (∃ i : Fin b.m, b.r i = z) ↔ z ∈ indices b.n ∧ z ∉ b.pins.map Prod.fst :=
  index b Prod.fst (valid b).2.1 (fun p hp => ((valid b).1 p hp).1) z

theorem col_index (b : Input) (z : ℤ) :
    (∃ i : Fin b.m, b.c i = z) ↔ z ∈ indices b.n ∧ z ∉ b.pins.map Prod.snd :=
  index b Prod.snd (valid b).2.2.1 (fun p hp => ((valid b).1 p hp).2) z

def decode (b : Input) (e : Cell b.m) : Point := (b.r e.1,b.c e.2)

theorem unique_decode (b : Input) : Function.Injective (decode b) := by
  intro e f eq
  exact Prod.ext (b.frame.r_inj (congrArg Prod.fst eq)) (b.frame.c_inj (congrArg Prod.snd eq))

theorem support (fr : Torus21.Fractional b.n b.pins S.toList h Z u) :
    S ⊆ b.E.image (decode b) := by
  rintro ⟨r,c⟩ hq
  obtain ⟨⟨hr,hc⟩,safe⟩ := Common.available.mp (fr.allowed (mem_toList.mpr hq))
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

noncomputable def weight (b : Input) (S : Finset Point) (u : Point → ℤ) (Z : ℤ) (e : Cell b.m) : ℝ :=
  (if decode b e ∈ S then (u (decode b e) : ℝ) else 0) / Z

theorem on_line (fr : Torus21.Fractional b.n b.pins S.toList h Z u)
    (P : Cell b.m → Prop) [DecidablePred P] (a : Kind) (z : ℤ)
    (same : ∀ e, P e ↔ coord a (decode b e) = z) :
    ∑ e ∈ b.E.filter P, weight b S u Z e =
      (dot S.toList (physical a z) u : ℝ) / Z := by
  let f : Point → ℝ := fun p => if p ∈ S then (u p : ℝ) else 0
  let D : Point → Prop := fun p => coord a p = z
  let _ : DecidablePred D := fun p => inferInstanceAs (Decidable (coord a p = z))
  change ∑ e ∈ b.E.filter P, f (decode b e) / Z = _
  simp only [div_eq_mul_inv,← sum_mul]
  congr 1
  calc
    _ = ∑ p ∈ (b.E.image (decode b)).filter D, f p := by
      rw [sum_filter,sum_filter,sum_image (unique_decode b).injOn]
      exact sum_congr rfl fun e _ => if_congr (same e) rfl rfl
    _ = ∑ p ∈ S.filter D, f p := by
      symm
      apply sum_subset (filter_subset_filter _ (support fr))
      intro p hp hn
      have miss : p ∉ S := fun m => hn (mem_filter.mpr ⟨m,(mem_filter.mp hp).2⟩)
      simp [f,miss]
    _ = ∑ p ∈ S.filter D, (u p : ℝ) :=
      sum_congr rfl fun p hp => by simp [f, (mem_filter.mp hp).1]
    _ = _ := by
      unfold dot total
      rw [sum_map_toList,Int.cast_sum,sum_filter]
      apply sum_congr rfl
      intro p _
      by_cases e : coord a p = z <;> simp [physical,e]

#print axioms index
#print axioms support
#print axioms on_line
end Queens.Audit168
