import Queens.Bounds.BranchAffine

namespace Queens.AffineJoin

abbrev Space (E : Type) := E → Prop
abbrev Store (I E : Type) := I → Space E

variable {X E I : Type} (ev : E → X → Bool) (sol : X → Prop) (chosen : I → X → Prop)

def Models (b : Space E) (x : X) := ∀ e, b e → ev e x = false

def Sound (s : Store I E) : Prop :=
  ∀ x, sol x → ∀ i, chosen i x → Models ev (s i) x

def extend (a b : Space E) : Space E := fun e => a e ∨ b e

theorem extend_iff (a b : Space E) (x : X) :
    Models ev (extend a b) x ↔ Models ev a x ∧ Models ev b x := by
  constructor
  · intro h
    exact ⟨fun e he => h e (.inl he),fun e he => h e (.inr he)⟩
  · rintro ⟨ha,hb⟩ e (u|v)
    · exact ha e u
    · exact hb e v

/-- Intersect the consequences, not the generating lists. A child with
no models contributes no restriction to the intersection. -/
def common (line : List I) (arms : Store I E) : Space E :=
  fun e => ∀ i ∈ line, ∀ x, Models ev (arms i) x → ev e x = false

theorem common_sound {line : List I} {arms : Store I E} {x : X} {i : I}
    (mem : i ∈ line) (model : Models ev (arms i) x) :
    Models ev (common ev line arms) x :=
  fun _ h => h i mem x model

def Covers (guard : X → Prop) (line : List I) : Prop :=
  ∀ x, sol x → guard x → ∃ i ∈ line, chosen i x

/-- Derivations use one snapshot of the conditional equation systems.
A split can recursively refine each child under both active conditions.
Composition permits many lines and repeated passes through the same lines. -/
inductive Derive (s : Store I E) : (X → Prop) → Space E → Space E → Prop where
  | keep (g b) : Derive s g b b
  | add {g b} (i : I) (forced : ∀ x, sol x → g x → chosen i x) :
      Derive s g b (extend b (s i))
  | split {g b line} (arms : Store I E) (cover : Covers sol chosen g line)
      (children : ∀ i ∈ line, Derive s (fun x => g x ∧ chosen i x)
        (extend b (s i)) (arms i)) :
      Derive s g b (common ev line arms)
  | seq {g a b c} : Derive s g a b → Derive s g b c → Derive s g a c

variable {ev sol chosen} {s : Store I E} {g : X → Prop} {a b : Space E}

theorem preserves (valid : Sound ev sol chosen s) (proof : Derive ev sol chosen s g a b)
    {x : X} (hx : sol x) (active : g x) (old : Models ev a x) : Models ev b x := by
  induction proof with
  | keep => exact old
  | add i forced =>
    exact (extend_iff ev _ _ _).mpr ⟨old,valid x hx i (forced x hx active)⟩
  | split arms cover _ ih =>
    obtain ⟨i,mem,on⟩ := cover x hx active
    exact common_sound ev mem (ih i mem ⟨active,on⟩
      ((extend_iff ev _ _ _).mpr ⟨old,valid x hx i on⟩))
  | seq _ _ ih1 ih2 => exact ih2 active (ih1 active old)

/-- Even on assignments that are not solutions, no old equation is lost. -/
theorem increasing (proof : Derive ev sol chosen s g a b) : ∀ e, a e → b e := by
  induction proof with
  | keep => exact fun _ h => h
  | add => exact fun _ h => .inl h
  | split arms cover _ ih =>
    intro e h i mem x model
    exact model e (ih i mem e (.inl h))
  | seq _ _ ih1 ih2 => exact fun e h => ih2 e (ih1 e h)

theorem one_line {line : List I} (cover : Covers sol chosen g line) (base : Space E) :
    Derive ev sol chosen s g base (common ev line (fun i => extend base (s i))) :=
  .split _ cover (fun _ _ => .keep _ _)

/-- A changed store replaces only the system of the target condition. -/
structure Update (ev : E → X → Bool) (sol : X → Prop) (chosen : I → X → Prop)
    (s t : Store I E) (i : I) : Prop where
  proof : Derive ev sol chosen s (chosen i) (s i) (t i)
  same : ∀ j, j ≠ i → t j = s j

variable {t : Store I E} {i : I}

theorem update_sound (valid : Sound ev sol chosen s) (step : Update ev sol chosen s t i) :
    Sound ev sol chosen t := by
  intro x hx j on
  by_cases eq : j = i
  · subst j
    exact preserves valid step.proof hx on (valid x hx i on)
  · rw [step.same j eq]
    exact valid x hx j on

/-- Store updates may read earlier results, including other conditional
systems updated in the same sweep. -/
inductive Run (ev : E → X → Bool) (sol : X → Prop) (chosen : I → X → Prop) :
    Store I E → List I → Store I E → Prop where
  | start (s : Store I E) : Run ev sol chosen s [] s
  | next {s t u : Store I E} {i : I} {log : List I} :
      Update ev sol chosen s t i → Run ev sol chosen t log u →
      Run ev sol chosen s (i :: log) u

theorem run_sound {log : List I} (valid : Sound ev sol chosen s)
    (run : Run ev sol chosen s log t) : Sound ev sol chosen t := by
  induction run with
  | start => exact valid
  | next step _ ih => exact ih (update_sound valid step)

theorem exclude (valid : Sound ev sol chosen s) (empty : ¬∃ x, Models ev (s i) x) :
    ∀ x, sol x → ¬chosen i x := fun x hx hi => empty ⟨x,valid x hx i hi⟩

theorem inconsistent (truth : ∀ x, ev e x = true) (stored : b e) : ¬∃ x, Models ev b x := by
  rintro ⟨x,h⟩
  exact Bool.noConfusion ((truth x).symm.trans (h e stored))

section Bound
variable {d : Nat} (rank : Space E → Fin (d+2))

def potential (s : Store I E) : List I → Nat
  | [] => 0
  | i::ids => (rank (s i)).val + potential s ids

theorem ceiling (s : Store I E) (ids : List I) :
    potential rank s ids ≤ ids.length * (d+1) := by
  induction ids with
  | nil => simp [potential]
  | cons i ids ih =>
    rw [potential,List.length_cons,Nat.succ_mul]
    have := (rank (s i)).isLt
    omega

theorem gain (step : Update ev sol chosen s t i)
    (strict : (rank (s i)).val < (rank (t i)).val) (ids : List I) :
    potential rank s ids ≤ potential rank t ids ∧
    (i ∈ ids → potential rank s ids < potential rank t ids) := by
  induction ids with
  | nil => simp [potential]
  | cons j ids ih =>
    rw [potential,potential]
    by_cases eq : j = i
    · subst j
      omega
    · rw [step.same j eq]
      simp [Ne.symm eq]
      omega

/-- Only productive changes are counted. Use d+1 for an inconsistent space. -/
inductive Growth (ev : E → X → Bool) (sol : X → Prop) (chosen : I → X → Prop) (rank : Space E → Fin (d+2)) (ids : List I) :
    Store I E → Nat → Store I E → Prop where
  | stop (s : Store I E) : Growth ev sol chosen rank ids s 0 s
  | step {s t u : Store I E} {i : I} {n : Nat} (update : Update ev sol chosen s t i) (tracked : i ∈ ids)
      (strict : (rank (s i)).val < (rank (t i)).val)
      (tail : Growth ev sol chosen rank ids t n u) : Growth ev sol chosen rank ids s (n+1) u

theorem productive_bound {ids : List I} {n : Nat} (run : Growth ev sol chosen rank ids s n t) :
    n ≤ ids.length * (d+1) := by
  have h : potential rank s ids + n ≤ potential rank t ids := by
    induction run with
    | stop => omega
    | step update tracked strict _ ih =>
      have := (gain rank update strict ids).2 tracked
      omega
  have := ceiling rank t ids
  omega

end Bound
namespace Ordinary
open Queens.BranchAffine

def active : Option Cell → Board → Prop
  | none, _ => True
  | some (r,c), f => f r = c

variable {n : Nat} {pins : Clues} {guard : Board → Prop}

theorem row_cover {r : Int} (hr : r ∈ indices n) :
    Covers (Completes n pins) active guard ((indices n).map fun c => some (r,c)) := by
  intro f sol _
  obtain ⟨lo,hi⟩ := mem_indices.mp hr
  have col := mem_indices.mpr (sol.1.1 r lo hi)
  exact ⟨some (r,f r),List.mem_map.mpr ⟨_,col,rfl⟩,rfl⟩

theorem column_cover {c : Int} (hc : c ∈ indices n) :
    Covers (Completes n pins) active guard ((indices n).map fun r => some (r,c)) := by
  intro f sol _
  have distinct : (indices n).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    exact (List.nodup_iff_pairwise_ne.mp List.nodup_range).imp fun ne eq => ne (by omega)
  have image : ((indices n).map f).Nodup := by
    apply List.nodup_iff_pairwise_ne.mpr
    apply List.pairwise_map.mpr
    apply (List.nodup_iff_pairwise_ne.mp distinct).imp_of_mem
    intro r u hr hu ne
    obtain ⟨lr,ur⟩ := mem_indices.mp hr
    obtain ⟨lu,uu⟩ := mem_indices.mp hu
    exact (sol.1.2 r u lr ur lu uu ne).1
  have mem : c ∈ (indices n).map f := by
    apply Classical.byContradiction
    intro absent
    have sub : c :: (indices n).map f ⊆ indices n := by
      intro d hd
      rcases List.mem_cons.mp hd with rfl | hit
      · exact hc
      · obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hit
        obtain ⟨l,h⟩ := mem_indices.mp hr
        exact mem_indices.mpr (sol.1.1 r l h)
    have := (List.nodup_cons.mpr ⟨absent,image⟩).length_le_of_subset sub
    simp at this
    omega
  obtain ⟨r,hr,eq⟩ := List.mem_map.mp mem
  exact ⟨some (r,c),List.mem_map.mpr ⟨r,hr,rfl⟩,eq⟩

theorem no_completion {start finish : Store (Option Cell) Affine} {log : List (Option Cell)}
    (valid : Sound Affine.eval (Completes n pins) active start)
    (run : Run Affine.eval (Completes n pins) active start log finish)
    (bad : finish none ⟨true,[]⟩) : ¬ ∃ f, Completes n pins f := by
  rintro ⟨f,sol⟩
  have eq := run_sound valid run f sol none trivial _ bad
  exact Bool.noConfusion eq

end Ordinary
#print axioms preserves
#print axioms increasing
#print axioms one_line
#print axioms run_sound
#print axioms exclude
#print axioms productive_bound
#print axioms Ordinary.row_cover
#print axioms Ordinary.column_cover
#print axioms Ordinary.no_completion
end Queens.AffineJoin
