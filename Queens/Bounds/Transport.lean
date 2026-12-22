import Queens.Bounds.OrdinarySpec

namespace Queens.Transport

open Symmetry (Point apart)
open OrdinarySpec (Legal points graph present strict_iff legal_iff)

variable {n : Nat} {C P Q E : Clues} {f : Board} {x p : Point}

/-- A solution using only the current pool of physical squares. -/
def Fits (n : Nat) (C P : Clues) (f : Board) :=
  Completes n C f ∧ points n f ⊆ P

def erase (P : Clues) (x : Point) := P.filter (fun p => decide (p ≠ x))

@[simp] theorem mem_erase : p ∈ erase P x ↔ p ∈ P ∧ p ≠ x := by
  simp [erase]

def inside (n : Nat) (p : Point) := p.1 ∈ indices n ∧ p.2 ∈ indices n

/-- Restrictions apply only to x itself and to squares compatible with x. -/
def source (n : Nat) (x p : Point) := inside n p ∧ (p = x ∨ apart p x)

structure Step where
  drop : Point
  send : Point → Point

/-- An explicit finite map with identity default. The first listed image wins. -/
def table (x : Point) (pairs : List (Point × Point)) : Step :=
  ⟨x, fun p => (pairs.lookup p).getD p⟩

def Certified (n : Nat) (C P : Clues) (s : Step) : Prop :=
  (∀ p ∈ C, s.send p = p) ∧
  (∀ p ∈ P, source n s.drop p →
    inside n (s.send p) ∧ s.send p ∈ erase P s.drop) ∧
  (∀ p ∈ P, source n s.drop p →
    ∀ q ∈ P, source n s.drop q → apart p q → apart (s.send p) (s.send q))

local instance (p q : Point) : Decidable (apart p q) := by
  unfold apart
  infer_instance
local instance (n : Nat) (p : Point) : Decidable (inside n p) := by
  unfold inside
  infer_instance
local instance (n : Nat) (x p : Point) : Decidable (source n x p) := by
  unfold source
  infer_instance

instance (n : Nat) (C P : Clues) (s : Step) : Decidable (Certified n C P s) := by
  unfold Certified
  infer_instance

/-- Read an unordered list of queens back as one column per row. -/
def read (E : Clues) (r : Int) := (E.lookup r).getD 0

private theorem rows_full (h : Legal n E) (size : E.length = n)
    {r : Int} (hr : r ∈ indices n) : r ∈ E.map Prod.fst := by
  apply Classical.byContradiction
  intro missing
  have nd := List.nodup_cons.mpr ⟨missing,h.2.1⟩
  have sub : r :: E.map Prod.fst ⊆ indices n := by
    intro t ht
    rcases List.mem_cons.mp ht with rfl|mem
    · exact hr
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp mem
    exact (h.1 p hp).1
  have bound := nd.length_le_of_subset sub
  simp [size,indices] at bound
  omega

theorem reassemble (h : Legal n E) (size : E.length = n) (pins : C ⊆ E)
    (pool : E ⊆ P) : Fits n C P (read E) := by
  have valid := (strict_iff.mp h).1
  have agrees (p : Point) (hp : p ∈ E) : read E p.1 = p.2 := by
    simp [read,(valid.1 p hp).2.2]
  have all (r : Int) (hr : r ∈ indices n) : (r,read E r) ∈ E := by
    obtain ⟨p,hp,rfl⟩ := List.mem_map.mp (rows_full h size hr)
    rw [agrees p hp]
    exact hp
  refine ⟨⟨⟨?_,?_⟩,?_⟩,?_⟩
  · intro r lo hi
    exact mem_indices.mp (h.1 _ (all r (mem_indices.mpr ⟨lo,hi⟩))).2
  · intro r t lr ur lt ut ne
    exact valid.2 _ (all r (mem_indices.mpr ⟨lr,ur⟩)) _
      (all t (mem_indices.mpr ⟨lt,ut⟩)) ne
  · intro p hp
    have b := mem_indices.mp (h.1 p (pins hp)).1
    exact ⟨b.1,b.2,agrees p (pins hp)⟩
  · intro p hp
    obtain ⟨hr,e⟩ := (present p).mp hp
    have m := all p.1 hr
    rw [e] at m
    exact pool m

variable {s : Step}

theorem compatible (legal : Legal n (points n f)) (hit : x ∈ points n f)
    (p : Point) (hp : p ∈ points n f) : source n x p := by
    refine ⟨legal.1 p hp,?_⟩
    by_cases eq : p.1 = x.1
    · left
      have a := ((present p).mp hp).2
      rw [eq,((present x).mp hit).2] at a
      exact Prod.ext eq a.symm
    · exact Or.inr ⟨eq,(strict_iff.mp legal).1.2 p hp _ hit eq⟩

theorem transport (cert : Certified n C P s) (ok : Fits n C P f)
    (hit : s.drop ∈ points n f) :
    Fits n C (erase P s.drop) (read ((points n f).map s.send)) := by
  obtain ⟨legal,pins⟩ := graph.mpr ok.1
  have src := compatible legal hit
  have images (p : Point) (hp : p ∈ (points n f).map s.send) :
      inside n p ∧ p ∈ erase P s.drop := by
    obtain ⟨q,hq,rfl⟩ := List.mem_map.mp hp
    exact cert.2.1 q (ok.2 hq) (src q hq)
  refine reassemble (legal_iff.mpr ⟨fun p hp => (images p hp).1,?_⟩)
    (by simp [points,indices]) ?_ (fun {p} hp => (images p hp).2)
  · apply List.pairwise_map.mpr
    apply (legal_iff.mp legal).2.imp_of_mem
    intro p q hp hq a
    exact cert.2.2 p (ok.2 hp) (src p hp) q (ok.2 hq) (src q hq) a
  · intro p hp
    exact List.mem_map.mpr ⟨p,pins hp,cert.1 p hp⟩

def move (n : Nat) (s : Step) (f : Board) : Board :=
  if s.drop ∈ points n f then read ((points n f).map s.send) else f

theorem move_ok (cert : Certified n C P s) (ok : Fits n C P f) :
    Fits n C (erase P s.drop) (move n s f) := by
  unfold move
  split
  · exact transport cert ok (by assumption)
  · rename_i miss
    refine ⟨ok.1,?_⟩
    intro p hp
    exact mem_erase.mpr ⟨ok.2 hp, fun eq => miss (eq ▸ hp)⟩

theorem delete_iff (cert : Certified n C P s) :
    (∃ f, Fits n C P f) ↔ ∃ g, Fits n C (erase P s.drop) g := by
  constructor
  · rintro ⟨f,h⟩
    exact ⟨_,move_ok cert h⟩
  · rintro ⟨g,h⟩
    exact ⟨g,h.1,fun {_} hp => (mem_erase.mp (h.2 hp)).1⟩

/-- The certificate is rechecked in each current pool. Failure leaves no conclusion. -/
def replay (n : Nat) (C : Clues) : Clues → List Step → Option Clues
  | P, [] => some P
  | P, s :: ss =>
      if s.drop ∈ P ∧ Certified n C P s then replay n C (erase P s.drop) ss else none

def forward (n : Nat) : List Step → Board → Board
  | [], f => f
  | s :: ss, f => forward n ss (move n s f)

variable {ss : List Step}

theorem replay_ok (accepted : replay n C P ss = some Q) :
    Q ⊆ P ∧ ∀ g, Fits n C P g → Fits n C Q (forward n ss g) := by
  induction ss generalizing P with
  | nil =>
    simp only [replay,Option.some.injEq] at accepted
    subst P
    exact ⟨fun {_} hp => hp, fun _ h => h⟩
  | cons s ss ih =>
    simp only [replay] at accepted
    split at accepted
    · rename_i cert
      obtain ⟨sub,ok⟩ := ih accepted
      exact ⟨fun {_} hp => (mem_erase.mp (sub hp)).1,
        fun g hg => ok _ (move_ok cert.2 hg)⟩
    · contradiction

private theorem shrinks (hx : x ∈ P) : (erase P x).length < P.length := by
  induction P with
  | nil => contradiction
  | cons p P ih =>
    by_cases e : p = x
    · subst p
      simpa [erase] using Nat.lt_succ_of_le
        (List.length_filter_le (fun q => decide (q ≠ x)) P)
    · have m := ih ((List.mem_cons.mp hx).resolve_left (Ne.symm e))
      simpa [erase,List.filter_cons,e] using m

theorem replay_length (accepted : replay n C P ss = some Q) :
    ss.length + Q.length ≤ P.length := by
  induction ss generalizing P with
  | nil =>
    simp only [replay,Option.some.injEq] at accepted
    simp [accepted]
  | cons s ss ih =>
    simp only [replay] at accepted
    split at accepted
    · rename_i cert
      have smaller := shrinks cert.1
      have rest := ih accepted
      rw [List.length_cons]
      omega
    · contradiction

theorem replay_iff (accepted : replay n C P ss = some Q) :
    (∃ f, Fits n C P f) ↔ ∃ g, Fits n C Q g := by
  obtain ⟨sub,ok⟩ := replay_ok accepted
  constructor
  · rintro ⟨g,h⟩
    exact ⟨_,ok g h⟩
  · rintro ⟨g,h⟩
    exact ⟨g,h.1,h.2.trans sub⟩

def square (n : Nat) : Clues :=
  (indices n).flatMap (fun r => (indices n).map (fun c => (r,c)))

theorem mem_square : p ∈ square n ↔ inside n p := by
  rcases p with ⟨r,c⟩
  simp [square,inside]

theorem trail_bound (accepted : replay n C (square n) ss = some Q) :
    ss.length + Q.length ≤ n*n := by
  have len : (square n).length = n*n := by
    simp only [square,List.length_flatMap,List.length_map,List.map_const']
    simp [indices]
  exact len ▸ replay_length accepted

theorem full_iff : Fits n C (square n) f ↔ Completes n C f := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro p hp
  exact mem_square.mpr ((graph.mpr h).1.1 p hp)

theorem ordinary (accepted : replay n C (square n) ss = some Q) :
    (∃ f, Completes n C f) ↔ ∃ g, Completes n C g ∧ points n g ⊆ Q :=
  (exists_congr (fun _ => full_iff.symm)).trans (replay_iff accepted)

theorem ordinary_move (accepted : replay n C (square n) ss = some Q)
    (h : Completes n C f) : Fits n C Q (forward n ss f) :=
  (replay_ok accepted).2 _ (full_iff.mpr h)

/-- Keep every pin itself and discard all other squares attacking pins. -/
def initial (n : Nat) (C : Clues) := (square n).filter (fun p =>
  decide (∀ x ∈ C, source n x p))

theorem initial_iff : Fits n C (initial n C) f ↔ Completes n C f := by
  refine ⟨fun h => h.1,fun h => ⟨h,?_⟩⟩
  intro p hp
  refine List.mem_filter.mpr ⟨(full_iff.mpr h).2 hp,decide_eq_true ?_⟩
  exact fun x hx => compatible (graph.mpr h).1 ((graph.mpr h).2 hx) p hp

theorem pinned (accepted : replay n C (initial n C) ss = some Q) :
    (∃ f, Completes n C f) ↔ ∃ g, Completes n C g ∧ points n g ⊆ Q :=
  (exists_congr (fun _ => initial_iff.symm)).trans (replay_iff accepted)

/-- A known avoiding solution gives a certificate by collapsing each row.
    This needs no bijectivity on the entire source. -/
def collapse (x : Point) (g : Board) : Step := ⟨x,fun p => (p.1,g p.1)⟩

theorem collapse_ok (h : Fits n C (erase P x) f) :
    Certified n C P (collapse x f) := by
  have mapped (p : Point) (src : source n x p) : (p.1,f p.1) ∈ points n f :=
    (present _).mpr ⟨src.1.1,rfl⟩
  refine ⟨?_,?_,?_⟩
  · intro p hp
    exact Prod.ext rfl (h.1.2 p hp).2.2
  · intro p _ src
    exact ⟨(graph.mpr h.1).1.1 _ (mapped p src),h.2 (mapped p src)⟩
  · intro p _ src q _ src' a
    exact ⟨a.1,(strict_iff.mp (graph.mpr h.1).1).1.2 _ (mapped p src)
      _ (mapped q src') a.1⟩

theorem exists_cert_iff (feasible : ∃ f, Fits n C P f) :
    (∃ t : Point → Point, Certified n C P ⟨x,t⟩) ↔
      ∃ g, Fits n C (erase P x) g := by
  constructor
  · rintro ⟨t,cert⟩
    exact (delete_iff cert).mp feasible
  · rintro ⟨g,hg⟩
    exact ⟨_,collapse_ok hg⟩

/-- A pinned example. Both transformations exchange rows with columns. -/
def first : Step := ⟨(1,2),Symmetry.transpose⟩
def second : Step := ⟨(2,3),Symmetry.transpose⟩
def undo : Step := ⟨(2,1),Symmetry.transpose⟩

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem pinned_example : replay 5 [(0,0)] (square 5) [first,second] =
    some (erase (erase (square 5) (1,2)) (2,3)) := by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem stale_example : replay 5 [(0,0)] (square 5) [first,undo] = none :=
  by decide +kernel

set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem sparse_example : replay 5 [(0,0)] (initial 5 [(0,0)]) [first,second] =
    some (erase (erase (initial 5 [(0,0)]) (1,2)) (2,3)) := by decide +kernel

#print axioms sparse_example
#eval (indices 5).map (forward 5 [first,second] (line 5 0))
#print axioms reassemble
#print axioms transport
#print axioms move_ok
#print axioms delete_iff
#print axioms trail_bound
#print axioms replay_ok
#print axioms replay_iff
#print axioms ordinary
#print axioms ordinary_move
#print axioms pinned
#print axioms exists_cert_iff
#print axioms pinned_example
#print axioms stale_example
end Queens.Transport
