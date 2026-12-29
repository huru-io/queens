import Std

namespace Queens

/-- Ordinary chessboard geometry, with signed diagonal labels. -/
def Safe (r c s d : Int) : Prop :=
  c ≠ d ∧ r + c ≠ s + d ∧ r - c ≠ s - d

/-- One column for each row, all coordinates zero based. -/
def Solution (n : Int) (f : Int → Int) : Prop :=
  (∀ r, 0 ≤ r → r < n → 0 ≤ f r ∧ f r < n) ∧
  ∀ r s, 0 ≤ r → r < n → 0 ≤ s → s < n → r ≠ s → Safe r (f r) s (f s)

theorem corner_four (f : Int → Int) (sol : Solution 4 f) : f 0 ≠ 0 := by
  intro h
  obtain ⟨ranges, pairs⟩ := sol
  have r1 := ranges 1 (by decide) (by decide)
  have r2 := ranges 2 (by decide) (by decide)
  have r3 := ranges 3 (by decide) (by decide)
  have h01 := pairs 0 1 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h02 := pairs 0 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h03 := pairs 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h12 := pairs 1 2 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h13 := pairs 1 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  have h23 := pairs 2 3 (by decide) (by decide) (by decide) (by decide) (by decide)
  unfold Safe at *
  omega

#print axioms corner_four



private theorem cancelSix {n x : Int} (h : n % 6 = 1 ∨ n % 6 = 5)
    (mul : n ∣ 6*x) : n ∣ x := by
  obtain ⟨v,w,hvw⟩ : ∃ v w : Int, 6*v + n*w = 1 := by
    rcases h with h | h
    · exact ⟨-(n/6),1,by omega⟩
    · exact ⟨n/6+1,-1,by omega⟩
  have e : x = v*(6*x) + n*(w*x) := by
    calc
      x = (6*v+n*w)*x := by rw [hvw, Int.one_mul]
      _ = _ := by rw [Int.add_mul, Int.mul_comm 6 v, Int.mul_assoc, Int.mul_assoc]
  exact e.symm ▸ (Int.dvd_add (Int.dvd_mul_of_dvd_right (b:=v) mul) (show n ∣ n*(w*x) from ⟨w*x,rfl⟩))

def line (n b r : Int) := (2*r+b)%n

theorem slope_two {n : Int} (pos : 0 < n) (h : n % 6 = 1 ∨ n % 6 = 5)
    (b : Int) : Solution n (line n b) := by
  constructor
  · intro r _ _
    exact ⟨Int.emod_nonneg _ (by omega),Int.emod_lt_of_pos _ pos⟩
  intro r s lr ur ls us ne
  have impossible (dv : n ∣ 6*(r-s)) : False := by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (cancelSix h dv) (by omega)
    omega
  have dvd {a b : Int} (eq : a%n = b%n) : n ∣ a-b :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  unfold Safe line
  refine ⟨fun e => impossible ?_, fun e => impossible ?_, fun e => impossible ?_⟩
  · rw [show 6*(r-s) = 3*((2*r+b)-(2*s+b)) by omega]
    exact Int.dvd_mul_of_dvd_right (dvd e)
  · have hh := congrArg (· % n) e
    simp only [Int.add_emod_emod] at hh
    rw [show 6*(r-s) = 2*((r+(2*r+b))-(s+(2*s+b))) by omega]
    exact Int.dvd_mul_of_dvd_right (dvd hh)
  · have hh := congrArg (· % n) e
    simp only [Int.sub_emod_emod] at hh
    rw [show 6*(r-s) = -6*((r-(2*r+b))-(s-(2*s+b))) by omega]
    exact Int.dvd_mul_of_dvd_right (dvd hh)

/-- A solution through any prescribed square for all n congruent to 1 or 5 mod 6. -/
theorem through_one {n i j : Int} (h : n % 6 = 1 ∨ n % 6 = 5)
    (_hi : 0 ≤ i) (_ui : i < n) (hj : 0 ≤ j) (uj : j < n) :
    Solution n (line n (j-2*i)) ∧ line n (j-2*i) i = j := by
  refine ⟨slope_two (by omega) h _, ?_⟩
  unfold line
  rw [show 2*i+(j-2*i)=j by omega, Int.emod_eq_of_lt hj uj]

#print axioms through_one



/-- Number of rows in class a mod p, assuming 0 ≤ a < p and n ≥ 0. -/
def count (n p a : Int) : Int := (n - 1 - a) / p + 1

/-- The outer pattern separates columns and both diagonal families modulo p. -/
def Separated (p : Int) (t : Int → Int) : Prop :=
  ∀ a b, 0 ≤ a → a < p → 0 ≤ b → b < p → a ≠ b →
    t a % p ≠ t b % p ∧
    (a + t a) % p ≠ (b + t b) % p ∧
    (a - t a) % p ≠ (b - t b) % p

/-- Combine child boards g a, one per residue a, in the outer pattern t. -/
def lift (p : Int) (t : Int → Int) (g : Int → Int → Int) (r : Int) : Int :=
  t (r % p) + p * g (r % p) (r / p)

private theorem below {n p a x : Int} (hp : 0 < p) :
    x < count n p a ↔ a + p * x < n := by
  have e : x ≤ (n - 1 - a) / p ↔ p * x ≤ n - 1 - a := by
    rw [Int.le_ediv_iff_mul_le hp, Int.mul_comm x p]
  unfold count
  omega

private theorem within {p a b x y u v : Int} (hp : p ≠ 0)
    (h : Safe x u y v) :
    Safe (a + p * x) (b + p * u) (a + p * y) (b + p * v) := by
  obtain ⟨hc, hs, hd⟩ := h
  refine ⟨fun e => hc (Int.eq_of_mul_eq_mul_left hp ?_),
    fun e => hs (Int.eq_of_mul_eq_mul_left hp ?_),
    fun e => hd (Int.eq_of_mul_eq_mul_left hp ?_)⟩
  · omega
  · rw [Int.mul_add, Int.mul_add]
    omega
  · rw [Int.mul_sub, Int.mul_sub]
    omega

private theorem across {p a b c d x y u v : Int}
    (h : c % p ≠ d % p ∧ (a + c) % p ≠ (b + d) % p ∧
      (a - c) % p ≠ (b - d) % p) :
    Safe (a + p * x) (c + p * u) (b + p * y) (d + p * v) := by
  obtain ⟨hc, hs, hd⟩ := h
  refine ⟨fun e => hc ?_, fun e => hs ?_, fun e => hd ?_⟩
  · simpa only [Int.add_mul_emod_self_left] using congrArg (· % p) e
  · have eq : (a + c) + p * (x + u) = (b + d) + p * (y + v) := by
      rw [Int.mul_add, Int.mul_add]
      omega
    simpa only [Int.add_mul_emod_self_left] using congrArg (· % p) eq
  · have eq : (a - c) + p * (x - u) = (b - d) + p * (y - v) := by
      rw [Int.mul_sub, Int.mul_sub]
      omega
    simpa only [Int.add_mul_emod_self_left] using congrArg (· % p) eq

/-- A sound lift even when p does not divide n. The outer pattern must map
    each residue to a column residue with the same number of elements. -/
theorem lift_solution {n p : Int} {t : Int → Int} {g : Int → Int → Int}
    (hp : 0 < p) (sep : Separated p t)
    (shape : ∀ a, 0 ≤ a → a < p →
      0 ≤ t a ∧ t a < p ∧ count n p a = count n p (t a))
    (kids : ∀ a, 0 ≤ a → a < p → Solution (count n p a) (g a)) :
    Solution n (lift p t g) := by
  have nz : p ≠ 0 := by omega
  have lo (r : Int) := Int.emod_nonneg r nz
  have hi (r : Int) := Int.emod_lt_of_pos r hp
  have low (r : Int) (hr : 0 ≤ r) := Int.ediv_nonneg hr (Int.le_of_lt hp)
  have high (r : Int) (hr : r < n) : r / p < count n p (r % p) := by
    rw [below hp, Int.emod_add_mul_ediv]
    exact hr
  constructor
  · intro r hr hr'
    obtain ⟨ta, _, sizes⟩ := shape _ (lo r) (hi r)
    obtain ⟨gc, gc'⟩ := (kids _ (lo r) (hi r)).1 _ (low r hr) (high r hr')
    rw [sizes, below hp] at gc'
    exact ⟨Int.add_nonneg ta (Int.mul_nonneg (Int.le_of_lt hp) gc), gc'⟩
  · intro r s hr hr' hs hs' ne
    suffices Safe (r % p + p * (r / p)) (lift p t g r)
        (s % p + p * (s / p)) (lift p t g s) by
      simpa only [Int.emod_add_mul_ediv] using this
    by_cases eq : r % p = s % p
    · have diff : r / p ≠ s / p := by
        intro e
        apply ne
        calc
          r = r % p + p * (r / p) := (Int.emod_add_mul_ediv r p).symm
          _ = s % p + p * (s / p) := by rw [e, eq]
          _ = s := Int.emod_add_mul_ediv s p
      have hsBound := high s hs'
      rw [← eq] at hsBound
      unfold lift
      rw [← eq]
      exact within nz ((kids _ (lo r) (hi r)).2 _ _
        (low r hr) (high r hr') (low s hs) hsBound diff)
    · exact across (sep _ _ (lo r) (hi r) (lo s) (hi s) eq)

/-- A clue survives the lift if both its residue and quotient agree. -/
theorem lift_clue {p r c : Int} {t : Int → Int} {g : Int → Int → Int}
    (outer : t (r % p) = c % p) (child : g (r % p) (r / p) = c / p) :
    lift p t g r = c := by
  unfold lift
  rw [outer, child, Int.emod_add_mul_ediv]

#print axioms lift_solution
#print axioms lift_clue



namespace Patch
abbrev Clues := List (Int × Int)
abbrev Template := Int → Bool → Int
abbrev Choice := Int × Bool
abbrev Clause := Choice × Choice

/-- A clause excludes choosing both indicated row/bit options.
    Repeating an option gives a unit clause. -/
def Sat (σ : Int → Bool) (cs : List Clause) : Prop :=
  ∀ c ∈ cs, σ c.1.1 ≠ c.1.2 ∨ σ c.2.1 ≠ c.2.2

def board (T : Template) (σ : Int → Bool) (r : Int) := T r (σ r)

def Complete (n : Int) (Q : Clues) (f : Int → Int) : Prop :=
  Solution n f ∧ ∀ p ∈ Q, f p.1 = p.2

private def pairs {α β : Type} (xs : List α) (ys : List β) :=
  xs.flatMap fun x => ys.map fun y => (x,y)

private theorem mem_pairs {α β : Type} {x : α} {y : β} {xs : List α} {ys : List β} :
    (x,y) ∈ pairs xs ys ↔ x ∈ xs ∧ y ∈ ys := by
  simp [pairs, List.mem_flatMap, List.mem_map]

private theorem len_pairs {α β : Type} (xs : List α) (ys : List β) :
    (pairs xs ys).length = xs.length * ys.length := by
  induction xs with
  | nil => simp [pairs]
  | cons a xs ih =>
    unfold pairs at *
    simp [ih, Nat.succ_mul, Nat.add_comm]

def choices (n : Int) : List Choice :=
  pairs ((List.range n.toNat).map (fun (i : Nat) => (i : Int))) [false,true]

theorem mem_choices {r n : Int} {b : Bool} :
    (r,b) ∈ choices n ↔ 0 ≤ r ∧ r < n := by
  rw [choices, mem_pairs, List.mem_map]
  constructor
  · rintro ⟨⟨i,hi,e⟩,_⟩
    rw [List.mem_range] at hi
    omega
  · intro h
    exact ⟨⟨r.toNat,List.mem_range.mpr (by omega), by omega⟩, by cases b <;> simp⟩

def Allowed (n : Int) (Q : Clues) (r c : Int) :=
  (0 ≤ c ∧ c < n) ∧ ∀ p ∈ Q, p.1 = r → c = p.2

def Bad (n : Int) (Q : Clues) (T : Template) (x y : Choice) :=
  (x = y ∧ ¬Allowed n Q x.1 (T x.1 x.2)) ∨
  (x.1 ≠ y.1 ∧ ¬Safe x.1 (T x.1 x.2) y.1 (T y.1 y.2))

instance (n : Int) (Q : Clues) (T : Template) (x y : Choice) :
    Decidable (Bad n Q T x y) := by
  unfold Bad Allowed Safe
  infer_instance

/-- Executable reduction to a list of two-literal clauses. -/
def clauses (n : Int) (Q : Clues) (T : Template) : List Clause :=
  (pairs (choices n) (choices n)).filter fun c => decide (Bad n Q T c.1 c.2)

theorem clause_bound (n : Int) (Q : Clues) (T : Template) :
    (clauses n Q T).length ≤ (n.toNat * 2) * (n.toNat * 2) := by
  unfold clauses
  apply Nat.le_trans (List.length_filter_le _ _)
  simp [choices, len_pairs]

theorem mem_clauses {n r s : Int} {b d : Bool} {Q : Clues} {T : Template} :
    ((r,b),(s,d)) ∈ clauses n Q T ↔
    ((0 ≤ r ∧ r < n) ∧ (0 ≤ s ∧ s < n)) ∧ Bad n Q T (r,b) (s,d) := by
  simp only [clauses, List.mem_filter, mem_pairs, mem_choices, decide_eq_true_eq]

/-- Every assignment satisfying the generated formula produces a completion.
    Conversely every assignment producing a completion satisfies the formula. -/
theorem correctness {n : Int} {Q : Clues} (hq : ∀ p ∈ Q, 0 ≤ p.1 ∧ p.1 < n)
    (T : Template) (σ : Int → Bool) :
    Sat σ (clauses n Q T) ↔ Complete n Q (board T σ) := by
  constructor
  · intro sat
    have ok (r s : Int) (hr : 0 ≤ r ∧ r < n) (hs : 0 ≤ s ∧ s < n) :
        ¬Bad n Q T (r,σ r) (s,σ s) := by
      intro bad
      rcases sat _ (mem_clauses.mpr ⟨⟨hr,hs⟩,bad⟩) with h | h <;> exact h rfl
    have allow (r : Int) (hr : 0 ≤ r ∧ r < n) : Allowed n Q r (board T σ r) := by
      unfold Allowed
      exact Decidable.byContradiction (fun h => ok r r hr hr (.inl ⟨rfl,h⟩))
    refine ⟨⟨fun r l u => (allow r ⟨l,u⟩).1, ?_⟩, ?_⟩
    · intro r s l u l' u' ne
      unfold board Safe
      exact Decidable.byContradiction (fun h => ok r s ⟨l,u⟩ ⟨l',u'⟩ (.inr ⟨ne,h⟩))
    · intro p hp
      exact (allow p.1 (hq p hp)).2 p hp rfl
  · rintro ⟨⟨range,sep⟩,clues⟩ ⟨⟨r,b⟩,⟨s,d⟩⟩ hc
    obtain ⟨⟨⟨lr,ur⟩,⟨ls,us⟩⟩,bad⟩ := mem_clauses.mp hc
    change σ r ≠ b ∨ σ s ≠ d
    by_cases hb : σ r = b
    · right
      intro hd
      subst b d
      rcases bad with ⟨_,h⟩ | ⟨ne,h⟩
      · apply h
        refine ⟨range r lr ur, ?_⟩
        intro p hp e
        change p.1 = r at e
        subst r
        exact clues p hp
      · exact h (sep r s lr ur ls us ne)
    · exact .inl hb

/-- No assumptions on T. These can be arbitrary deformations, even two
    individually invalid templates. Rows outside the board are immaterial. -/
theorem patch_iff {n : Int} {Q : Clues} (hq : ∀ p ∈ Q, 0 ≤ p.1 ∧ p.1 < n)
    (T : Template) :
    (∃ σ, Sat σ (clauses n Q T)) ↔
    ∃ f, Complete n Q f ∧ ∀ r, 0 ≤ r → r < n → ∃ b, f r = T r b := by
  constructor
  · rintro ⟨σ,hs⟩
    exact ⟨board T σ,(correctness hq T σ).mp hs,fun r _ _ => ⟨σ r,rfl⟩⟩
  · rintro ⟨f,⟨⟨range,sep⟩,clues⟩,support⟩
    let σ := fun r => if f r = T r false then false else true
    have same (r : Int) (l : 0 ≤ r) (u : r < n) : board T σ r = f r := by
      obtain ⟨b,h⟩ := support r l u
      unfold board
      dsimp [σ]
      split
      · exact Eq.symm (by assumption)
      · cases b
        · contradiction
        · exact h.symm
    refine ⟨σ,(correctness hq T σ).mpr ⟨⟨?_,?_⟩,?_⟩⟩
    · intro r l u
      rw [same r l u]
      exact range r l u
    · intro r s l u l' u' ne
      rw [same r l u, same s l' u']
      exact sep r s l u l' u' ne
    · intro p hp
      exact (same p.1 (hq p hp).1 (hq p hp).2).trans (clues p hp)

#print axioms patch_iff
#print axioms clause_bound
end Patch



def fromList (l : List Int) (r : Int) := l[r.toNat]?.getD 0

def parentA := fromList [6,1,5,9,0,4,8,11,3,7,10,2]
def parentB := fromList [1,6,2,10,7,3,11,8,4,0,9,5]
def repaired (r : Int) := if r = 6 ∨ r = 7 then parentA r else parentB r

theorem rows_check {n : Nat} {f : Int → Int}
    (bounds : ∀ i : Fin n, 0 ≤ f i.val ∧ f i.val < (n : Int))
    (attacks : ∀ i j : Fin n, i ≠ j → Safe i.val (f i.val) j.val (f j.val)) :
    Solution n f := by
  constructor
  · intro r lr ur
    simpa only [Int.toNat_of_nonneg lr] using bounds ⟨r.toNat,by omega⟩
  · intro r s lr ur ls us ne
    have h := attacks ⟨r.toNat,by omega⟩ ⟨s.toNat,by omega⟩ (by
      intro e
      have := congrArg Fin.val e
      dsimp at this
      omega)
    simpa only [Int.toNat_of_nonneg lr,Int.toNat_of_nonneg ls] using h

set_option maxRecDepth 4096 in
set_option maxHeartbeats 2000000 in
theorem repair_works :
    Solution 12 repaired ∧ repaired 0 = 1 ∧ repaired 1 = 6 := by
  refine ⟨rows_check (n:=12) ?_ ?_, by decide, by decide⟩
  · decide
  · unfold Safe
    decide

#print axioms repair_works



abbrev Clues := List (Int × Int)
abbrev Board := Int → Int

/-- Out-of-bounds clues have no completion. Repeated identical clues are harmless. -/
def Completes (n : Nat) (C : Clues) (f : Board) : Prop :=
  Solution n f ∧ ∀ q ∈ C, 0 ≤ q.1 ∧ q.1 < n ∧ f q.1 = q.2

def indices (n : Nat) := (List.range n).map (fun i : Nat => (i : Int))

@[simp] theorem mem_indices {r : Int} {n : Nat} :
    r ∈ indices n ↔ 0 ≤ r ∧ r < n := by
  simp only [indices, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨i, hi, rfl⟩
    omega
  · intro h
    exact ⟨r.toNat, by omega, by omega⟩

/-- Correct partial assignment to exactly the first k rows, disregarding later rows. -/
def Prefix (n : Nat) (C : Clues) (k : Nat) (f : Board) : Prop :=
  ∀ r ∈ indices k, (0 ≤ f r ∧ f r < n) ∧
    (∀ q ∈ C, q.1 = r → f r = q.2) ∧
    (∀ s ∈ indices k, r ≠ s → Safe r (f r) s (f s))

instance (n : Nat) (C : Clues) (k : Nat) (f : Board) :
    Decidable (Prefix n C k f) := by
  unfold Prefix Safe
  infer_instance

def pushCol (f : Board) (k : Nat) (c : Int) : Board :=
  fun r => if r = k then c else f r

/-- Keep exactly the extensions that do not violate a constraint in the prefix. -/
def frontier (n : Nat) (C : Clues) : Nat → List Board
  | 0 => [fun _ => 0]
  | k+1 => ((frontier n C k).flatMap fun f => (indices n).map (pushCol f k)).filter
      fun g => decide (Prefix n C (k+1) g)

theorem frontier_sound {n k : Nat} {C : Clues} {g : Board}
    (hg : g ∈ frontier n C k) : Prefix n C k g := by
  cases k with
  | zero =>
    intro r hr
    have := mem_indices.mp hr
    omega
  | succ k =>
    rw [frontier] at hg
    exact of_decide_eq_true (List.mem_filter.mp hg).2

theorem prefix_of_agreement {n k : Nat} {C : Clues} {f g : Board}
    (sol : Completes n C f) (bound : k ≤ n)
    (agree : ∀ r ∈ indices k, g r = f r) : Prefix n C k g := by
  intro r hr
  rw [agree r hr]
  have h := mem_indices.mp hr
  refine ⟨sol.1.1 r h.1 (by omega), ?_, ?_⟩
  · intro q hq e
    rw [← e]
    exact (sol.2 q hq).2.2
  · intro s hs ne
    rw [agree s hs]
    have i := mem_indices.mp hs
    exact sol.1.2 r s h.1 (by omega) i.1 (by omega) ne

theorem frontier_complete {n : Nat} {C : Clues} {f : Board}
    (sol : Completes n C f) (k : Nat) (bound : k ≤ n) :
    ∃ g ∈ frontier n C k, ∀ r ∈ indices k, g r = f r := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0, by simp [frontier], ?_⟩
    intro r hr
    have := mem_indices.mp hr
    omega
  | succ k ih =>
    obtain ⟨g,hg,eq⟩ := ih (by omega)
    let next := pushCol g k (f k)
    have agree : ∀ r ∈ indices (k+1), next r = f r := by
      intro r hr
      have := mem_indices.mp hr
      unfold next pushCol
      split
      · congr 1
        omega
      · exact eq r (mem_indices.mpr (by omega))
    refine ⟨next, ?_, agree⟩
    rw [frontier, List.mem_filter]
    refine ⟨List.mem_flatMap.mpr ⟨g, hg, List.mem_map.mpr ⟨f k, ?_, rfl⟩⟩,
      decide_eq_true (prefix_of_agreement sol bound agree)⟩
    exact mem_indices.mpr (sol.1.1 k (by omega) (by omega))

def solve (n : Nat) (C : Clues) : List Board :=
  if ∀ q ∈ C, q.1 ∈ indices n then frontier n C n else []

theorem solve_sound {n : Nat} {C : Clues} {g : Board}
    (h : g ∈ solve n C) : Completes n C g := by
  unfold solve at h
  split at h
  next valid =>
    have p := frontier_sound h
    refine ⟨⟨?_, ?_⟩, ?_⟩
    · intro r lo hi
      exact (p r (mem_indices.mpr ⟨lo,hi⟩)).1
    · intro r s lo hi lo' hi' ne
      exact (p r (mem_indices.mpr ⟨lo,hi⟩)).2.2 s (mem_indices.mpr ⟨lo',hi'⟩) ne
    · intro q hq
      have hq' := valid q hq
      have b := mem_indices.mp hq'
      exact ⟨b.1,b.2,(p q.1 hq').2.1 q hq rfl⟩
  next => simp at h

theorem solve_complete {n : Nat} {C : Clues} {f : Board} (h : Completes n C f) :
    ∃ g ∈ solve n C, ∀ r ∈ indices n, g r = f r := by
  have ok : ∀ q ∈ C, q.1 ∈ indices n := by
    intro q hq
    have := h.2 q hq
    exact mem_indices.mpr ⟨this.1,this.2.1⟩
  rw [solve, ite_eq_left ok]
  exact frontier_complete h n (by omega)

theorem solve_iff (n : Nat) (C : Clues) :
    (∃ g, g ∈ solve n C) ↔ ∃ f, Completes n C f := by
  constructor
  · rintro ⟨g,h⟩
    exact ⟨g,solve_sound h⟩
  · rintro ⟨f,h⟩
    obtain ⟨g,hg,_⟩ := solve_complete h
    exact ⟨g,hg⟩

theorem solve_empty_iff (n : Nat) (C : Clues) :
    solve n C = [] ↔ ¬∃ f, Completes n C f := by
  rw [← solve_iff]
  cases solve n C <;> simp

/-- Kernel-reduced example of an impossibility certificate using the exact algorithm. -/
theorem corner_four_by_search : ¬∃ f, Completes 4 [(0,0)] f := by
  apply (solve_empty_iff _ _).mp
  rfl

set_option maxRecDepth 100000 in
set_option maxHeartbeats 5000000 in
theorem eight_two_clues_by_search : ¬∃ f, Completes 8 [(0,1),(5,5)] f := by
  apply (solve_empty_iff _ _).mp
  rfl

#print axioms eight_two_clues_by_search
#print axioms corner_four_by_search
#print axioms solve_sound
#print axioms solve_complete
#print axioms solve_iff
#eval (solve 4 [(0,0)]).length
#eval (solve 4 [(0,1)]).map fun f => (indices 4).map f
#eval (solve 8 [(0,1),(5,5)]).length

/-- The two parents of the successful 12-row repair each have a diagonal attack. -/
theorem broken_parents : ¬Solution 12 parentA ∧ ¬Solution 12 parentB := by
  constructor
  · intro h
    have bad := (h.2 0 3 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
    exact bad (by decide)
  · intro h
    have bad := (h.2 0 7 (by decide) (by decide) (by decide) (by decide) (by decide)).2.2
    exact bad (by decide)

theorem separated_line {n : Int} (pos : 0 < n) (h : n % 6 = 1 ∨ n % 6 = 5)
    (b : Int) : Separated n (line n b) := by
  intro r s lr ur ls us ne
  have impossible (dv : n ∣ 6*(r-s)) : False := by
    have := Int.eq_zero_of_dvd_of_natAbs_lt_natAbs (cancelSix h dv) (by omega)
    omega
  have dvd {a b : Int} (eq : a%n = b%n) : n ∣ a-b :=
    Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp eq)
  unfold line
  simp only [Int.emod_emod, Int.add_emod_emod, Int.sub_emod_emod]
  refine ⟨fun e => impossible ?_, fun e => impossible ?_, fun e => impossible ?_⟩
  · rw [show 6*(r-s) = 3*((2*r+b)-(2*s+b)) by omega]
    exact Int.dvd_mul_of_dvd_right (dvd e)
  · rw [show 6*(r-s) = 2*((r+(2*r+b))-(s+(2*s+b))) by omega]
    exact Int.dvd_mul_of_dvd_right (dvd e)
  · rw [show 6*(r-s) = -6*((r-(2*r+b))-(s-(2*s+b))) by omega]
    exact Int.dvd_mul_of_dvd_right (dvd e)

/-- For positive `p` congruent to 1 or 5 modulo 6, a board of side `5p` allows five
independent column choices in each of the first `p` rows, all congruent to twice
the row modulo `p`. -/
theorem five_choices {p : Int} (pos : 0 < p) (h : p % 6 = 1 ∨ p % 6 = 5)
    (digit : Int → Int) (bounds : ∀ r, 0 ≤ r → r < p → 0 ≤ digit r ∧ digit r < 5) :
    ∃ f, Solution (5*p) f ∧ ∀ r, 0 ≤ r → r < p →
      f r = line p 0 r + p * digit r := by
  have size (a : Int) (lo : 0 ≤ a) (hi : a < p) : count (5*p) p a = 5 := by
    have lo' := (below (n:=5*p) (a:=a) (x:=4) pos).mpr (by omega)
    have hi' : ¬5 < count (5*p) p a := fun e => by
      have := (below (n:=5*p) (a:=a) (x:=5) pos).mp e
      omega
    omega
  let t := line p 0
  let g := fun (a : Int) => line 5 (digit a)
  refine ⟨lift p t g, lift_solution pos (separated_line pos h 0) ?_ ?_, ?_⟩
  · intro a lo hi
    have rng := (slope_two pos h 0).1 a lo hi
    exact ⟨rng.1,rng.2,(size a lo hi).trans (size _ rng.1 rng.2).symm⟩
  · intro a lo hi
    rw [size _ lo hi]
    exact slope_two (by decide) (Or.inr (by decide)) _
  · intro r lo hi
    have z : r / p = 0 := Int.ediv_eq_zero_of_lt lo hi
    simp only [lift,Int.emod_eq_of_lt lo hi,z,t,g]
    have b := bounds r lo hi
    unfold line
    rw [show (2: Int)*0+digit r = digit r by omega, Int.emod_eq_of_lt b.1 b.2]

#print axioms five_choices
#print axioms broken_parents

namespace Library
abbrev Tpl := Int → Bool → Int
def hits (T : Tpl) (r c : Int) : Bool := T r false == c || T r true == c
def keep (L : List Tpl) (r c : Int) := L.filter (fun T => hits T r c)
def bump (T : Tpl) (r c : Int) : Nat := if hits T r c then 1 else 0

private theorem split_len (t : Tpl) (L : List Tpl) (r c : Int) :
    (keep (t::L) r c).length = bump t r c + (keep L r c).length := by
  cases h : hits t r c <;> simp [keep, bump, h, Nat.add_comm]

private theorem four_sum (p : Int) (hp : 0 < p) (L : List Tpl) (r c : Int) :
    (keep L r c).length + (keep L r (c+p)).length +
    (keep L r (c+2*p)).length + (keep L r (c+3*p)).length ≤ 2*L.length := by
  induction L with
  | nil => simp [keep]
  | cons t tail ih =>
    have cost : bump t r c + bump t r (c+p) + bump t r (c+2*p) + bump t r (c+3*p) ≤ 2 := by
      unfold bump hits
      simp only [Bool.or_eq_true, beq_iff_eq]
      split <;> split <;> split <;> split <;> omega
    simp only [split_len, List.length_cons]
    omega

private theorem shrink (p : Int) (hp : 0 < p) (L : List Tpl) (r c : Int) :
    ∃ j : Int, 0 ≤ j ∧ j < 5 ∧
      2*(keep L r (c+p*j)).length ≤ L.length := by
  have all := four_sum p hp L r c
  by_cases h : 2*(keep L r c).length ≤ L.length
  · exact ⟨0,by decide,by decide, by simpa using h⟩
  by_cases h1 : 2*(keep L r (c+p)).length ≤ L.length
  · exact ⟨1,by decide,by decide,by simpa using h1⟩
  by_cases h2 : 2*(keep L r (c+2*p)).length ≤ L.length
  · exact ⟨2,by decide,by decide,by simpa [Int.mul_comm p 2] using h2⟩
  exact ⟨3,by decide,by decide,by rw [Int.mul_comm p 3]; omega⟩

private theorem choose_digits (p : Int) (hp : 0 < p) (k : Nat) (L : List Tpl)
    (small : L.length < 2^k) :
    ∃ digit : Int → Int, (∀ r, 0 ≤ digit r ∧ digit r < 5) ∧
      ∀ T ∈ L, ∃ r : Int, 0 ≤ r ∧ r < (k : Int) ∧
        hits T r (line p 0 r + p*digit r) = false := by
  induction k generalizing L with
  | zero =>
    have := List.eq_nil_of_length_eq_zero (l:=L) (by simpa using small)
    subst L
    exact ⟨fun _ => 0,fun _ => (show (0:Int) ≤ 0 ∧ (0:Int) < 5 by decide),by simp⟩
  | succ k ih =>
    let c := line p 0 k
    obtain ⟨j, jl, ju, bound⟩ := shrink p hp L k c
    let L' := keep L k (c+p*j)
    have few : L'.length < 2^k := by
      change (keep L k (c+p*j)).length < 2^k
      rw [Nat.pow_succ] at small
      omega
    obtain ⟨ds,bd,miss⟩ := ih L' few
    let ds' := fun (r : Int) => if r = k then j else ds r
    refine ⟨ds',fun r => ?_, ?_⟩
    · dsimp [ds']
      split <;> first | exact ⟨jl,ju⟩ | exact bd r
    · intro T hT
      cases h : hits T k (c+p*j) with
      | false =>
        exact ⟨k,by omega,by omega,by simpa [ds', c] using h⟩
      | true =>
        have kept : T ∈ L' := List.mem_filter.mpr ⟨hT,h⟩
        obtain ⟨r,lo,hi,m⟩ := miss T kept
        exact ⟨r,lo,by omega,by simpa [ds',show r ≠ (k : Int) by omega] using m⟩

/-- For positive p congruent to 1 or 5 modulo 6 and k ≤ p, fix any library of fewer
than 2^k template pairs. Some solution of side 5p defeats every pair in that
library within its first k rows. This does not apply to templates
chosen in response to the clues. -/
theorem static_library_fails {p : Int} (pos : 0 < p) (h : p % 6 = 1 ∨ p % 6 = 5)
    (k : Nat) (kfit : (k : Int) ≤ p) (L : List Tpl) (small : L.length < 2^k) :
    ∃ f, Solution (5*p) f ∧ ∀ T ∈ L, ∃ r : Int, 0 ≤ r ∧ r < (k : Int) ∧
      f r ≠ T r false ∧ f r ≠ T r true := by
  obtain ⟨ds,bd,miss⟩ := choose_digits p pos k L small
  obtain ⟨f,sol,agree⟩ := five_choices pos h ds (fun r _ _ => bd r)
  refine ⟨f,sol,?_⟩
  intro T m
  obtain ⟨r,lr,ur,hm⟩ := miss T m
  refine ⟨r,lr,ur,?_⟩
  rw [agree r lr (by omega)]
  simp [hits] at hm
  exact ⟨Ne.symm hm.1,Ne.symm hm.2⟩

#print axioms static_library_fails
end Library

namespace Arithmetic

inductive Label where
  | row (r : Int) | col (c : Int) | plus (s : Int) | minus (d : Int)
  deriving DecidableEq

def cell (P : Label → Nat) (r c : Int) :=
  P (.row r) * P (.col c) * P (.plus (r+c)) * P (.minus (r-c))

/-- Distinct primes suffice. In fact, any labels greater than one that are
pairwise coprime suffice for the local attack test. -/
theorem coprime_cells (P : Label → Nat)
    (law : ∀ i j, (P i).Coprime (P j) ↔ i ≠ j) (r c s d : Int) :
    (cell P r c).Coprime (cell P s d) ↔ r ≠ s ∧ Safe r c s d := by
  simp [cell, Safe, Nat.coprime_mul_iff_left, Nat.coprime_mul_iff_right, law, and_assoc]

theorem arithmetic_solution (P : Label → Nat)
    (law : ∀ i j, (P i).Coprime (P j) ↔ i ≠ j) (n : Int) (f : Int → Int) :
    Solution n f ↔
    (∀ r, 0 ≤ r → r < n → 0 ≤ f r ∧ f r < n) ∧
    (∀ r s, 0 ≤ r → r < n → 0 ≤ s → s < n → r ≠ s →
      (cell P r (f r)).Coprime (cell P s (f s))) := by
  unfold Solution
  simp only [coprime_cells P law]
  grind

/-- Encode a list of labels as a product of their assigned positive integers. -/
def encode {α : Type} (P : α → Nat) : List α → Nat
  | [] => 1
  | a::xs => P a * encode P xs

private theorem encode_perm {α : Type} (P : α → Nat) {A B : List α} (h : A.Perm B) :
    encode P A = encode P B := by
  induction h with
  | nil => rfl
  | cons a _ ih => simp [encode, ih]
  | swap a b xs => simp [encode, Nat.mul_left_comm]
  | trans _ _ ih ih' => exact ih.trans ih'

/-- If distinct labels receive pairwise coprime natural numbers greater than one,
two products agree exactly when the label multisets agree. This also applies
to the slack factors for unused diagonals. -/
theorem product_iff_perm {α : Type} [DecidableEq α] (P : α → Nat)
    (large : ∀ x, 1 < P x) (disjoint : ∀ a b, a ≠ b → (P a).Coprime (P b))
    (A B : List α) : encode P A = encode P B ↔ A.Perm B := by
  have avoid (a : α) (X : List α) (h : a ∉ X) : (P a).Coprime (encode P X) := by
    induction X with
    | nil => exact Nat.coprime_one_right _
    | cons b X ih =>
      exact (disjoint a b (fun e => h (by simp [e]))).mul_right (ih (fun m => h (by simp [m])))
  refine ⟨?_,encode_perm P⟩
  induction A generalizing B with
  | nil =>
    intro h
    cases B with
    | nil => exact .nil
    | cons b B =>
      have eq : 1 = P b * encode P B := h
      have d := Nat.dvd_mul_right (P b) (encode P B)
      rw [←eq] at d
      have := Nat.le_of_dvd (by decide : 0 < 1) d
      have := large b
      omega
  | cons a A ih =>
    intro h
    have d : P a ∣ encode P B := h ▸ Nat.dvd_mul_right (P a) (encode P A)
    have m : a ∈ B := by
      apply Classical.byContradiction
      intro absent
      have e := (avoid a B absent).eq_one_of_dvd d
      have := large a
      omega
    apply List.cons_perm_iff_perm_erase.mpr
    refine ⟨m,ih _ (Nat.eq_of_mul_eq_mul_left (n := P a) (by have := large a; omega) ?_)⟩
    exact h.trans (encode_perm P (List.perm_cons_erase m))

#print axioms arithmetic_solution
#print axioms product_iff_perm
end Arithmetic
/-- If three clues fit one affine modular line, the modulus divides their
signed area determinant. No primality assumption is needed for this direction. -/
theorem modulus_dvd_area (p a b r c s d t e : Int)
    (h0 : p ∣ c - (a*r+b)) (h1 : p ∣ d - (a*s+b)) (h2 : p ∣ e - (a*t+b)) :
    p ∣ (s-r)*(e-c) - (t-r)*(d-c) := by
  obtain ⟨u,hu⟩ := h0
  obtain ⟨v,hv⟩ := h1
  obtain ⟨w,hw⟩ := h2
  refine ⟨(s-r)*(w-u) - (t-r)*(v-u), ?_⟩
  have ec : e = a*t+b+p*w := by omega
  have dc : d = a*s+b+p*v := by omega
  have cc : c = a*r+b+p*u := by omega
  rw [ec,dc,cc]
  grind only
#print axioms modulus_dvd_area

end Queens
namespace Symmetry
abbrev Point := Int × Int
def apart (x y : Point) : Prop := x.1 ≠ y.1 ∧ x.2 ≠ y.2 ∧ x.1+x.2 ≠ y.1+y.2 ∧ x.1-x.2 ≠ y.1-y.2
def transpose (x : Point) : Point := (x.2,x.1)
def rotate (n : Int) (x : Point) : Point := (x.2,n-1-x.1)
theorem transpose_iff (x y : Point) : apart (transpose x) (transpose y) ↔ apart x y := by
  simp only [apart, transpose]
  omega
theorem rotate_iff (n : Int) (x y : Point) : apart (rotate n x) (rotate n y) ↔ apart x y := by
  simp only [apart, rotate]
  omega
/-- A transpose-invariant nonattacking set contains at most one queen. -/
theorem transposed_set_subsingleton {S : Point → Prop}
    (flip : ∀ x, S x → S (transpose x))
    (legal : ∀ x y, S x → S y → x ≠ y → apart x y) :
    ∀ x y, S x → S y → x=y := by
  have diag (x : Point) (hx : S x) : x.1=x.2 := by
    by_cases h : x=transpose x
    · exact congrArg Prod.fst h
    · have e := (legal x (transpose x) hx (flip x hx) h).2.2.1
      simp only [transpose] at e
      omega
  intro x y hx hy
  apply Classical.byContradiction
  intro ne
  have e := (legal x y hx hy ne).2.2.2
  have dx := diag x hx
  have dy := diag y hy
  omega
#print axioms transposed_set_subsingleton
end Symmetry

namespace Queens.Colors

/-- Both board coordinates and palette colors range from 0 to n-1. -/
abbrev Index (n : Nat) := {x : Int // 0 ≤ x ∧ x < n}

/-- One helper for an ordered pair of rows and two colors the same distance apart. -/
structure Gadget (n : Nat) where
  r : Index n
  s : Index n
  a : Index n
  b : Index n
  rows : r.val < s.val
  gap : b.val - a.val = s.val - r.val

inductive Vertex (n : Nat) where
  | row (r : Index n)
  | helper (g : Gadget n)

/-- The row vertices form a clique. Each helper sees precisely its two rows. -/
def Adjacent {n : Nat} : Vertex n → Vertex n → Prop
  | .row r, .row s => r.val ≠ s.val
  | .row r, .helper g | .helper g, .row r => r = g.r ∨ r = g.s
  | .helper _, .helper _ => False

def Allowed {n : Nat} (C : Clues) : Vertex n → Int → Prop
  | .row r, c => (0 ≤ c ∧ c < n) ∧ ∀ q ∈ C, q.1 = r.val → c = q.2
  | .helper g, c => c = g.a.val ∨ c = g.b.val

/-- The preliminary row-bounds test also handles malformed clues. -/
def Coloring (n : Nat) (C : Clues) (χ : Vertex n → Int) : Prop :=
  (∀ q ∈ C, 0 ≤ q.1 ∧ q.1 < n) ∧
  (∀ v, Allowed C v (χ v)) ∧
  (∀ u v, Adjacent u v → χ u ≠ χ v)

def extend {n : Nat} (f : Board) : Vertex n → Int
  | .row r => f r.val
  | .helper g =>
      if f g.r.val = g.a.val ∨ f g.s.val = g.a.val then g.b.val else g.a.val

private theorem extend_separates {n : Nat} {f : Board} (sol : Solution n f) (g : Gadget n) :
    extend f (.helper g) ≠ f g.r.val ∧ extend f (.helper g) ≠ f g.s.val := by
  have ord := g.rows
  have gap := g.gap
  have h := sol.2 g.r.val g.s.val g.r.property.1 g.r.property.2 g.s.property.1 g.s.property.2 (by omega)
  unfold Safe at h
  simp only [extend]
  split <;> omega

theorem completion_to_coloring {n : Nat} {C : Clues} {f : Board} (h : Completes n C f) :
    Coloring n C (extend f) := by
  refine ⟨fun q hq => ⟨(h.2 q hq).1,(h.2 q hq).2.1⟩,?_,?_⟩
  · intro v
    cases v with
    | row r =>
      refine ⟨h.1.1 r.val r.property.1 r.property.2,?_⟩
      intro q hq eq
      change f r.val = q.2
      rw [←eq]
      exact (h.2 q hq).2.2
    | helper g =>
      change (if _ then _ else _) = _ ∨ (if _ then _ else _) = _
      split <;> simp_all
  · intro u v edge
    cases u with
    | row r =>
      cases v with
      | row s => exact (h.1.2 _ _ r.property.1 r.property.2 s.property.1 s.property.2 edge).1
      | helper g =>
        rcases edge with e | e <;> subst r
        · exact (extend_separates h.1 g).1.symm
        · exact (extend_separates h.1 g).2.symm
    | helper g =>
      cases v with
      | row r =>
        rcases edge with e | e <;> subst r
        · exact (extend_separates h.1 g).1
        · exact (extend_separates h.1 g).2
      | helper _ => exact False.elim edge

def readRows {n : Nat} (χ : Vertex n → Int) (r : Int) : Int :=
  if h : 0 ≤ r ∧ r < n then χ (.row ⟨r,h⟩) else 0

private theorem row_read {n : Nat} (χ : Vertex n → Int) (r : Index n) :
    readRows χ r.val = χ (.row r) := by simp [readRows,r.property]

private theorem ordered_safe {n : Nat} {C : Clues} {χ : Vertex n → Int}
    (h : Coloring n C χ) (r s : Index n) (ord : r.val < s.val) :
    Safe r.val (χ (.row r)) s.val (χ (.row s)) := by
  have ne := h.2.2 (.row r) (.row s) (show r.val ≠ s.val by omega)
  have rr := (h.2.1 (.row r)).1
  have ss := (h.2.1 (.row s)).1
  let x : Index n := ⟨χ (.row r),rr⟩
  let y : Index n := ⟨χ (.row s),ss⟩
  have deny (g : Gadget n) (er : g.r = r) (es : g.s = s) :
      ¬((g.a.val = x.val ∧ g.b.val = y.val) ∨ (g.b.val = x.val ∧ g.a.val = y.val)) := by
    have ar := h.2.2 (.helper g) (.row r) (.inl er.symm)
    have as' := h.2.2 (.helper g) (.row s) (.inr es.symm)
    have al := h.2.1 (.helper g)
    change χ (.helper g) = g.a.val ∨ χ (.helper g) = g.b.val at al
    change χ (.helper g) ≠ x.val at ar
    change χ (.helper g) ≠ y.val at as'
    omega
  refine ⟨ne, ?_, ?_⟩
  · intro clash
    have gap : x.val - y.val = s.val-r.val := by change χ (.row r) - χ (.row s) = _; omega
    exact deny ⟨r,s,y,x,ord,gap⟩ rfl rfl (.inr ⟨rfl,rfl⟩)
  · intro clash
    have gap : y.val - x.val = s.val-r.val := by change χ (.row s) - χ (.row r) = _; omega
    exact deny ⟨r,s,x,y,ord,gap⟩ rfl rfl (.inl ⟨rfl,rfl⟩)

theorem coloring_to_completion {n : Nat} {C : Clues} {χ : Vertex n → Int}
    (h : Coloring n C χ) : Completes n C (readRows χ) := by
  refine ⟨⟨?_,?_⟩,?_⟩
  · intro r l u
    let i : Index n := ⟨r,l,u⟩
    rw [row_read χ i]
    exact (h.2.1 (.row i)).1
  · intro r s l u l' u' ne
    let i : Index n := ⟨r,l,u⟩
    let j : Index n := ⟨s,l',u'⟩
    rw [row_read χ i,row_read χ j]
    by_cases ord : r < s
    · exact ordered_safe h i j ord
    · have rev := ordered_safe h j i (show s < r by omega)
      change Safe s (χ (.row j)) r (χ (.row i)) at rev
      unfold Safe at *
      omega
  · intro q hq
    obtain ⟨l,u⟩ := h.1 q hq
    let i : Index n := ⟨q.1,l,u⟩
    exact ⟨l,u,(row_read χ i).trans ((h.2.1 (.row i)).2 q hq rfl)⟩

theorem list_coloring_iff (n : Nat) (C : Clues) :
    (∃ χ, Coloring n C χ) ↔ ∃ f, Completes n C f :=
  ⟨fun ⟨_,h⟩ => ⟨_,coloring_to_completion h⟩,
   fun ⟨_,h⟩ => ⟨_,completion_to_coloring h⟩⟩

#print axioms list_coloring_iff
end Queens.Colors

namespace Queens.Colors
inductive FullVertex (n : Nat) where
  | original (v : Vertex n)
  | palette (c : Fin n)

def FullEdge {n : Nat} (C : Clues) : FullVertex n → FullVertex n → Prop
  | .original v, .original w => Adjacent v w
  | .palette i, .palette j => i ≠ j
  | .original v, .palette i | .palette i, .original v => ¬Allowed C v i.val

/-- The graph includes the palette clique. Colors in this predicate have no
    prescribed meaning. Malformed clue rows fail a preliminary bounds check. -/
def Ordinary (n : Nat) (C : Clues) (χ : FullVertex n → Int) : Prop :=
  (∀ q ∈ C, 0 ≤ q.1 ∧ q.1 < n) ∧ (∀ v, 0 ≤ χ v ∧ χ v < n) ∧
    (∀ v w, FullEdge C v w → χ v ≠ χ w)

def usePalette {n : Nat} (χ : Vertex n → Int) : FullVertex n → Int
  | .original v => χ v
  | .palette c => c.val

theorem add_palette {n : Nat} {C : Clues} {χ : Vertex n → Int} (h : Coloring n C χ) :
    Ordinary n C (usePalette χ) := by
  refine ⟨h.1,?_,?_⟩
  · intro v
    cases v with
    | palette i => change 0 ≤ (i.val : Int) ∧ (i.val : Int) < n; omega
    | original v =>
      cases v with
      | row r => exact (h.2.1 (.row r)).1
      | helper g =>
        change 0 ≤ χ (.helper g) ∧ χ (.helper g) < n
        rcases h.2.1 (.helper g) with ha | hb
        · rw [ha]; exact g.a.property
        · rw [hb]; exact g.b.property
  · have cross (v : Vertex n) (i : Fin n) (bad : ¬Allowed C v i.val) :
        χ v ≠ (i.val : Int) := fun e => bad (e ▸ h.2.1 v)
    intro v w adj
    cases v <;> cases w
    · exact h.2.2 _ _ adj
    · exact cross _ _ adj
    · exact (cross _ _ adj).symm
    · rename_i i j
      intro e
      apply adj
      apply Fin.ext
      change (i.val : Int) = j.val at e
      omega

private theorem palette_exhausts {n : Nat} {C : Clues} {χ : FullVertex n → Int}
    (h : Ordinary n C χ) (v : Vertex n) :
    ∃ i : Fin n, χ (.palette i) = χ (.original v) := by
  let p := fun i : Fin n => χ (.palette i)
  let used := (List.finRange n).map p
  have nodup : used.Nodup := (List.nodup_finRange n).map p (fun i j ne => h.2.2 _ _ ne)
  have covered : ∀ c ∈ used, c ∈ indices n := by
    intro c hc
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hc
    exact mem_indices.mpr (h.2.1 (.palette i))
  have all : χ (.original v) ∈ used := by
    apply Classical.byContradiction
    intro miss
    have unique := List.nodup_cons.mpr ⟨miss,nodup⟩
    have sub : (χ (.original v) :: used) ⊆ indices n := by
      intro c hc
      rcases List.mem_cons.mp hc with eq | mem
      · exact eq ▸ mem_indices.mpr (h.2.1 (.original v))
      · exact covered c mem
    have le := unique.length_le_of_subset sub
    simp [used,indices] at le
    omega
  obtain ⟨i,_,eq⟩ := List.mem_map.mp all
  exact ⟨i,eq⟩

theorem strip_palette {n : Nat} {C : Clues} {χ : FullVertex n → Int} (h : Ordinary n C χ) :
    ∃ ψ, Coloring n C ψ := by
  let name := fun v => Classical.choose (palette_exhausts h v)
  have named (v : Vertex n) : χ (.palette (name v)) = χ (.original v) :=
    Classical.choose_spec (palette_exhausts h v)
  refine ⟨fun v => ((name v).val : Int),h.1,?_,?_⟩
  · intro v
    apply Classical.byContradiction
    intro missing
    exact h.2.2 (.palette (name v)) (.original v) missing (named v)
  · intro v w adj eq
    change ((name v).val : Int) = (name w).val at eq
    have en : name v = name w := Fin.ext (by omega)
    exact h.2.2 (.original v) (.original w) adj
      ((named v).symm.trans (en ▸ named w))

theorem ordinary_coloring_iff (n : Nat) (C : Clues) :
    (∃ χ, Ordinary n C χ) ↔ ∃ f, Completes n C f := by
  rw [← list_coloring_iff]
  exact ⟨fun ⟨_,h⟩ => strip_palette h,fun ⟨_,h⟩ => ⟨_,add_palette h⟩⟩
#print axioms ordinary_coloring_iff
end Queens.Colors

namespace Queens

/-- Each state emits an affine digit and picks a successor from the input digit. -/
structure DigitRule (S : Type) where
  triple : S → Bool
  shift : S → Int
  next : S → Int → S

def outDigit {S : Type} (A : DigitRule S) (s : S) (a : Int) : Int :=
  ((if A.triple s then 3 else 2)*a+A.shift s)%5

theorem outDigit_separated {S : Type} (A : DigitRule S) (s : S) :
    Separated 5 (outDigit A s) := by
  intro a b ha ua hb ub ne
  unfold outDigit
  cases A.triple s <;> simp only [Bool.false_eq_true, ↓reduceIte,
    Int.emod_emod, Int.add_emod_emod, Int.sub_emod_emod] <;> omega

def digitBoard {S : Type} (A : DigitRule S) : Nat → S → Int → Int
  | 0, _, _ => 0
  | k+1, s, r => lift 5 (outDigit A s) (fun a => digitBoard A k (A.next s a)) r

private theorem digit_count {a m : Int} (lo : 0 ≤ a) (hi : a < 5) :
    count (m*5) 5 a = m := by
  unfold count
  omega

/-- For arbitrary state transitions and intercepts, every depth gives a full solution. -/
theorem digitBoard_solution {S : Type} (A : DigitRule S) (k : Nat) (s : S) :
    Solution ((5:Int)^k) (digitBoard A k s) := by
  induction k generalizing s with
  | zero =>
    constructor
    · intro r _ _
      simp [digitBoard]
    · intro r t lr ur lt ut ne
      simp at ur ut
      omega
  | succ k ih =>
    rw [Int.pow_succ]
    apply lift_solution (by decide) (outDigit_separated A s)
    · intro a lo hi
      have l : 0 ≤ outDigit A s a := Int.emod_nonneg _ (by decide)
      have u : outDigit A s a < 5 := Int.emod_lt_of_pos _ (by decide)
      exact ⟨l,u,(digit_count lo hi).trans (digit_count l u).symm⟩
    · intro a lo hi
      rw [digit_count lo hi]
      exact ih _

/-- Read the row and column digits together, least significant first. -/
def accepts {S : Type} (A : DigitRule S) : Nat → S → Int → Int → Prop
  | 0, _, _, c => c = 0
  | k+1, s, r, c =>
    outDigit A s (r%5) = c%5 ∧ accepts A k (A.next s (r%5)) (r/5) (c/5)

theorem accepts_iff {S : Type} (A : DigitRule S) (k : Nat) (s : S) (r c : Int) :
    accepts A k s r c ↔ digitBoard A k s r = c := by
  induction k generalizing s r c with
  | zero => exact eq_comm
  | succ k ih =>
    simp only [accepts, digitBoard, ih, lift]
    have l : 0 ≤ outDigit A s (r%5) := Int.emod_nonneg _ (by decide)
    have u : outDigit A s (r%5) < 5 := Int.emod_lt_of_pos _ (by decide)
    omega

/-- Checking every clue digitwise is sufficient for the ordinary completion specification. -/
theorem digitBoard_completes {S : Type} (A : DigitRule S) (k : Nat) (s : S)
    (C : Clues) (agree : ∀ q ∈ C,
      0 ≤ q.1 ∧ q.1 < (5:Int)^k ∧ accepts A k s q.1 q.2) :
    Completes (5^k) C (digitBoard A k s) := by
  have cast : ((5^k : Nat) : Int) = (5:Int)^k := by simp
  refine ⟨cast.symm ▸ digitBoard_solution A k s, ?_⟩
  intro q hq
  rw [cast]
  have h := agree q hq
  exact ⟨h.1,h.2.1,(accepts_iff A k s q.1 q.2).mp h.2.2⟩

#print axioms digitBoard_completes
#print axioms digitBoard_solution
end Queens
