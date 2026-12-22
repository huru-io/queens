import Queens.Bounds.ThresholdSlack

namespace Queens.ThresholdCut
open ThresholdSlack LineWeightNo Threshold25 GuardPrices Residual

/-- Prices indexed by r, c, s and d+n. Missing entries default to zero. -/
def dense (n : Nat) (r c s d : List Int) : Weights where
  row i := r[i]?.getD 0
  col i := c[i]?.getD 0
  sumDiag i := s[i]?.getD 0
  diffDiag i := d[(i + n).toNat]?.getD 0

def initial (n : Nat) (pins : Clues) : List Move :=
  actions ((rows n pins).flatMap fun r => (candidates n pins r).map (square r))
    (sums n pins) (diffs n pins)

def valid (w : Weights) (live : List Move) :=
  live.all (fun a => decide (0 ≤ charge w a))

def prune (w : Weights) (b : Int) (live : List Move) :=
  live.filter (fun a => decide (charge w a ≤ b))

def run (n : Nat) (pins : Clues) (live : List Move) : List Weights → Bool
  | [] => false
  | w :: more =>
    let b := costTotal n pins w
    valid w live && (decide (b < 0) || run n pins (prune w b live) more)

def check (n : Nat) (pins : Clues) (proof : List Weights) :=
  run n pins (initial n pins) proof

/-- Every complete solution has a fixed total under every price vector. -/
def Realized (n : Nat) (pins : Clues) (ms : List Move) :=
  ∀ w, total (charge w) ms = costTotal n pins w

theorem realize {n : Nat} {pins : Clues} {f : Board} (sol : Completes n pins f) :
    ∃ ms, ms ⊆ initial n pins ∧ Realized n pins ms := by
  have kept : ∀ p ∈ placement n pins f, Allowed n pins p := by
    intro p hp
    obtain ⟨r,hr,rfl⟩ := List.mem_map.mp hp
    exact ⟨r,hr,f r,(restrict_completion sol).2.1 ⟨r,hr⟩,rfl⟩
  have h := uses_lines sol _ kept _ _ labels
  obtain ⟨us,hs⟩ := h.sumsUsed
  obtain ⟨ud,hd⟩ := h.diffsUsed
  refine ⟨actions (placement n pins f) us ud, ?_,
    fun w => accounting w h.rowsUsed h.colsUsed hs hd⟩
  intro a ha
  simp only [initial,actions,List.mem_append,List.mem_map] at ha ⊢
  rcases ha with ((⟨p,hp,rfl⟩ | ⟨s,mem,rfl⟩) | ⟨d,mem,rfl⟩)
  · obtain ⟨r,hr,c,hc,rfl⟩ := kept p hp
    exact .inl (.inl ⟨_,List.mem_flatMap.mpr ⟨r,hr,List.mem_map.mpr ⟨c,hc,rfl⟩⟩,rfl⟩)
  · exact .inl (.inr ⟨s,hs.mem_iff.mp (List.mem_append.mpr (.inr mem)),rfl⟩)
  · exact .inr ⟨d,hd.mem_iff.mp (List.mem_append.mpr (.inr mem)),rfl⟩

variable {n : Nat} {pins : Clues} {live ms : List Move} {w : Weights}

theorem step (sol : Realized n pins ms) (kept : ms ⊆ live) (ok : valid w live = true) :
    0 ≤ costTotal n pins w ∧ ms ⊆ prune w (costTotal n pins w) live := by
  have h : Budget w (costTotal n pins w) ms :=
    ⟨sol w, fun a ha => of_decide_eq_true (List.all_eq_true.mp ok a (kept ha))⟩
  exact ⟨(sol w) ▸ nonneg h.2, fun _ ha => List.mem_filter.mpr
    ⟨kept ha, decide_eq_true (h.afford ha)⟩⟩

theorem run_sound {proof : List Weights} (sol : Realized n pins ms) (kept : ms ⊆ live) :
    run n pins live proof = false := by
  induction proof generalizing live with
  | nil => rfl
  | cons w more ih =>
    rw [run]
    by_cases ok : valid w live = true
    · obtain ⟨nonneg,sub⟩ := step sol kept ok
      simp [ih sub,show ¬costTotal n pins w < 0 by omega]
    · simp [show valid w live = false by simp_all]

theorem sound {proof : List Weights} (h : check n pins proof = true) :
    ¬ ∃ f, Completes n pins f := by
  rintro ⟨f,sol⟩
  obtain ⟨_,kept,r⟩ := realize sol
  exact Bool.noConfusion (h.symm.trans (run_sound r kept))

#print axioms realize
#print axioms step
#print axioms sound

end Queens.ThresholdCut
