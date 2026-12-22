import Queens.Bounds.Residual

namespace Queens.FirstWitness
open Residual

variable {n fuel : Nat} {pins : Clues} {r c : Int} {f : Board}

/-- Both outcomes refer to the original ordinary completion predicate. -/
def Correct (n : Nat) (pins : Clues) : Option Board → Prop
  | none => ¬ ∃ f, Completes n pins f
  | some f => Completes n pins f

theorem forget (ok : Completes n ((r,c)::pins) f) : Completes n pins f :=
  ⟨ok.1,fun p hp => ok.2 p (List.mem_cons_of_mem _ hp)⟩

theorem split_row (hr : r ∈ rows n pins) :
    (∃ f, Completes n pins f) ↔
    ∃ c ∈ candidates n pins r, ∃ f, Completes n ((r,c)::pins) f := by
  constructor
  · rintro ⟨f,ok⟩
    obtain ⟨lo,hi⟩ := mem_indices.mp (mem_rows.mp hr).1
    refine ⟨f r,(restrict_completion ok).2.1 ⟨r,hr⟩,f,ok.1,?_⟩
    intro p hp
    rcases List.mem_cons.mp hp with rfl|hp
    · exact ⟨lo,hi,rfl⟩
    · exact ok.2 p hp
  · rintro ⟨_,_,f,ok⟩
    exact ⟨f,forget ok⟩

theorem remove_row (c : Int) :
    rows n ((r,c)::pins) = (rows n pins).erase r := by
  have nd : (indices n).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp (fun h e => h (by omega)))
  have unique : (rows n pins).Nodup := nd.sublist List.filter_sublist
  rw [unique.erase_eq_filter]
  unfold rows
  rw [List.filter_filter]
  apply List.filter_congr
  intro i _
  cases h : i == r <;> simp [List.lookup,h,bne]

theorem decrement (hr : r ∈ rows n pins) (c : Int) :
    (rows n ((r,c)::pins)).length = (rows n pins).length - 1 := by
  rw [remove_row,List.length_erase_of_mem hr]

/-- Stable first minimum. -/
def pick (score : Int → Nat) : List Int → Option Int
  | [] => none
  | x::xs => match pick score xs with
    | none => some x
    | some y => if score x ≤ score y then some x else some y

theorem pick_spec (score : Int → Nat) (xs : List Int) :
    match pick score xs with
    | none => xs = []
    | some i => i ∈ xs ∧ ∀ j ∈ xs, score i ≤ score j := by
  induction xs with
  | nil => rfl
  | cons x xs ih =>
    rw [pick]
    cases eq : pick score xs with
    | none =>
      rw [eq] at ih
      change xs = [] at ih
      simp [ih]
    | some y =>
      rw [eq] at ih
      obtain ⟨mem,best⟩ := ih
      by_cases h : score x ≤ score y
      · simp only [ite_eq_left h]
        exact ⟨List.mem_cons_self,List.forall_mem_cons.mpr
          ⟨Nat.le_refl _,fun j hj => Nat.le_trans h (best j hj)⟩⟩
      · simp only [ite_eq_right h]
        exact ⟨List.mem_cons_of_mem _ mem,List.forall_mem_cons.mpr
          ⟨Nat.le_of_not_ge h,best⟩⟩

def choose (n : Nat) (pins : Clues) :=
  pick (fun i => (candidates n pins i).length) (rows n pins)

theorem choose_some (size : (rows n pins).length = fuel+1) :
    ∃ i, choose n pins = some i ∧ i ∈ rows n pins ∧
      ∀ j ∈ rows n pins, (candidates n pins i).length ≤ (candidates n pins j).length := by
  have spec := pick_spec (fun i => (candidates n pins i).length) (rows n pins)
  unfold choose
  cases eq : pick _ (rows n pins) with
  | none =>
    rw [eq] at spec
    change rows n pins = [] at spec
    simp [spec] at size
  | some i =>
    rw [eq] at spec
    exact ⟨i,rfl,spec⟩

def finish (n : Nat) (pins : Clues) : Option Board :=
  if Valid n pins then some (assemble (n:=n) (C:=pins) (fun _ => 0)) else none

theorem finish_correct (size : (rows n pins).length = 0) : Correct n pins (finish n pins) := by
  unfold finish
  split
  · rename_i legal
    have absent (i : {r // r ∈ rows n pins}) : False := by
      obtain ⟨v,h⟩ := i
      rw [List.eq_nil_of_length_eq_zero size] at h
      exact List.not_mem_nil h
    exact assemble_completion legal ⟨fun i => (absent i).elim,fun i => (absent i).elim⟩
  · rename_i bad
    exact fun ⟨_,ok⟩ => bad (restrict_completion ok).1

def dfs (n : Nat) : Nat → Clues → Option Board
  | 0, pins => finish n pins
  | k+1, pins => match choose n pins with
    | none => none
    | some i => (candidates n pins i).findSome? fun j => dfs n k ((i,j)::pins)

theorem dfs_correct (size : (rows n pins).length = fuel) : Correct n pins (dfs n fuel pins) := by
  induction fuel generalizing pins with
  | zero => exact finish_correct size
  | succ k ih =>
    obtain ⟨i,eq,hi,_⟩ := choose_some size
    simp only [dfs,eq]
    have child (j : Int) : Correct n ((i,j)::pins) (dfs n k ((i,j)::pins)) :=
      ih (by rw [decrement hi,size];omega)
    cases result : (candidates n pins i).findSome? (fun j => dfs n k ((i,j)::pins)) with
    | none =>
      change ¬ ∃ f, Completes n pins f
      rw [split_row hi]
      rintro ⟨j,hj,exists_child⟩
      have no := child j
      rw [List.findSome?_eq_none_iff.mp result j hj] at no
      exact no exists_child
    | some g =>
      obtain ⟨_,j,_,_,yes,_⟩ := List.findSome?_eq_some_iff.mp result
      have found := child j
      rw [yes] at found
      exact forget found

def solve (n : Nat) (pins : Clues) : Option Board :=
  if Valid n pins then dfs n (rows n pins).length pins else none

theorem solve_correct (n : Nat) (pins : Clues) : Correct n pins (solve n pins) := by
  unfold solve
  split
  · exact dfs_correct rfl
  · rename_i bad
    exact fun ⟨_,ok⟩ => bad (restrict_completion ok).1


theorem solve_sound (found : solve n pins = some f) : Completes n pins f := by
  have h := solve_correct n pins
  rw [found] at h
  exact h

theorem solve_none_iff (n : Nat) (pins : Clues) :
    solve n pins = none ↔ ¬ ∃ f, Completes n pins f := by
  have h := solve_correct n pins
  cases eq : solve n pins with
  | none =>
    rw [eq] at h
    exact ⟨fun _ => h,fun _ => rfl⟩
  | some g =>
    exact ⟨fun absurd => by contradiction,fun bad => (bad ⟨g,solve_sound eq⟩).elim⟩

/-- One unit counted for each application of the supplied Boolean test. -/
def probe (test : Int → Bool) : List Int → Option Int × Nat
  | [] => (none,0)
  | x::xs =>
    if test x then (some x,1)
    else
      let rest := probe test xs
      (rest.1,rest.2+1)

theorem probe_spec (test : Int → Bool) (xs : List Int) :
    (probe test xs).1 = xs.find? test ∧ (probe test xs).2 ≤ xs.length := by
  induction xs with
  | nil => exact ⟨rfl,Nat.le_refl _⟩
  | cons x xs ih =>
    cases h : test x <;> simp [probe,List.find?,h,ih.1,ih.2]

abbrev Oracle := Clues → Bool
def Exact (n : Nat) (oracle : Oracle) :=
  ∀ pins, oracle pins = true ↔ ∃ f, Completes n pins f

def ask (oracle : Oracle) (n : Nat) (pins : Clues) (i : Int) :=
  probe (fun j => oracle ((i,j)::pins)) (candidates n pins i)

def build (oracle : Oracle) (n : Nat) : Nat → Clues → Option Board × Nat
  | 0, pins => (finish n pins,0)
  | k+1, pins => match choose n pins with
    | none => (none,0)
    | some i =>
      let picked := ask oracle n pins i
      match picked.1 with
      | none => (none,picked.2)
      | some j =>
        let child := build oracle n k ((i,j)::pins)
        (child.1,picked.2+child.2)

def ExactUpTo (n limit : Nat) (oracle : Oracle) :=
  ∀ pins : Clues, pins.length ≤ limit → (oracle pins = true ↔ ∃ f, Completes n pins f)

theorem build_correct {oracle : Oracle} {limit : Nat} (honest : ExactUpTo n limit oracle)
    (size : (rows n pins).length = fuel) (cap : pins.length + fuel ≤ limit) : Correct n pins (build oracle n fuel pins).1 := by
  induction fuel generalizing pins with
  | zero => exact finish_correct size
  | succ k ih =>
    obtain ⟨i,eq,hi,_⟩ := choose_some size
    have test := (probe_spec (fun j => oracle ((i,j)::pins)) (candidates n pins i)).1
    simp only [build,eq,ask,test]
    cases found : (candidates n pins i).find? (fun j => oracle ((i,j)::pins)) with
    | none =>
      change ¬ ∃ f, Completes n pins f
      rw [split_row hi]
      rintro ⟨j,hj,exists_child⟩
      exact List.find?_eq_none.mp found j hj ((honest _ (by simp; omega)).mpr exists_child)
    | some j =>
      have yes := (honest ((i,j)::pins) (by simp; omega)).mp (List.find?_some (p:=fun j => oracle ((i,j)::pins)) found)
      have child := ih (pins:=(i,j)::pins) (by rw [decrement hi,size];omega) (by simp; omega)
      change Correct n pins (build oracle n k ((i,j)::pins)).1
      cases out : (build oracle n k ((i,j)::pins)).1 with
      | none =>
        rw [out] at child
        exact False.elim (child yes)
      | some g =>
        rw [out] at child
        exact forget child

theorem build_calls (oracle : Oracle) (n k : Nat) (pins : Clues) :
    (build oracle n k pins).2 ≤ n*k := by
  induction k generalizing pins with
  | zero => simp [build]
  | succ k ih =>
    rw [build]
    cases eq : choose n pins with
    | none => exact Nat.zero_le _
    | some i =>
      have ask_le : (ask oracle n pins i).2 ≤ (candidates n pins i).length :=
        (probe_spec _ _).2
      have cand : (candidates n pins i).length ≤ n := by
        have h : (candidates n pins i).length ≤ (indices n).length :=
          List.length_filter_le _ _
        simpa [indices] using h
      rw [Nat.mul_succ]
      simp only
      cases result : (ask oracle n pins i).1 with
      | none =>
        change (ask oracle n pins i).2 ≤ _
        omega
      | some j =>
        change (ask oracle n pins i).2 + (build oracle n k ((i,j)::pins)).2 ≤ _
        have := ih ((i,j)::pins)
        omega

def construct (oracle : Oracle) (n : Nat) (pins : Clues) :=
  build oracle n (rows n pins).length pins

theorem reduction_bounded {oracle : Oracle} (pins : Clues)
    (honest : ExactUpTo n (pins.length + (rows n pins).length) oracle) :
    Correct n pins (construct oracle n pins).1 ∧
    (construct oracle n pins).2 ≤ n * (rows n pins).length ∧
    (construct oracle n pins).2 ≤ n * n := by
  have rowBound : (rows n pins).length ≤ n := by
    have h : (rows n pins).length ≤ (indices n).length := List.length_filter_le _ _
    simpa [indices] using h
  have calls := build_calls oracle n (rows n pins).length pins
  exact ⟨build_correct honest rfl (Nat.le_refl _),calls,Nat.le_trans calls (Nat.mul_le_mul_left _ rowBound)⟩

theorem reduction {oracle : Oracle} (honest : Exact n oracle) (pins : Clues) :
    Correct n pins (construct oracle n pins).1 ∧
    (construct oracle n pins).2 ≤ n * (rows n pins).length ∧
    (construct oracle n pins).2 ≤ n * n :=
  reduction_bounded pins (fun q _ => honest q)

/-- The direct DFS supplies one executable oracle. -/
def decision (n : Nat) (pins : Clues) := (solve n pins).isSome

theorem decision_exact (n : Nat) : Exact n (decision n) := by
  intro pins
  unfold decision
  cases eq : solve n pins with
  | none =>
    have no := (solve_none_iff n pins).mp eq
    simp [no]
  | some g => exact ⟨fun _ => ⟨_,solve_sound eq⟩,fun _ => rfl⟩

def columns (n : Nat) (result : Option Board) :=
  result.map fun f => (indices n).map f

example : columns 0 (solve 0 []) = some [] := by decide +kernel
example : columns 1 (solve 1 [(0,0),(0,0)]) = some [0] := by decide +kernel
example : decision 3 [(0,-1)] = false := by decide +kernel
example : decision 4 [(0,0)] = false := by decide +kernel
example : columns 4 (solve 4 [(0,1)]) = some [1,3,0,2] := by decide +kernel
example : decision 4 [(0,1),(1,2)] = false := by decide +kernel
example : (construct (decision 4) 4 [(0,0)]).1.isSome = false := by decide +kernel
example : columns 4 (construct (decision 4) 4 [(0,1)]).1 = some [1,3,0,2] := by decide +kernel
example : (construct (decision 4) 4 [(0,1)]).2 = 3 := by decide +kernel

#eval columns 8 (solve 8 [])
#eval columns 8 (solve 8 [(0,1),(5,5)])
#eval columns 12 (solve 12 [(0,2),(4,1)])
#eval (construct (decision 8) 8 []).2

#print axioms split_row
#print axioms decrement
#print axioms choose_some
#print axioms solve_correct
#print axioms solve_sound
#print axioms solve_none_iff
#print axioms build_calls
#print axioms reduction_bounded
#print axioms reduction
#print axioms decision_exact

end Queens.FirstWitness
