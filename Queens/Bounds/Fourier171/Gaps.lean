import Queens.Bounds.Fourier171.Cycle

/-! A sorted gradient from the two directional crossings of each short prefix. -/
namespace Queens.Fourier171
open Finset
noncomputable section

def gap (x : ℕ → ℝ) (i : ℕ) := x i - x (i+1)
def flow (x : ℕ → ℝ) (a b j : ℕ) :=
  if a ≤ j ∧ j < b then gap x j else 0

theorem band (v : ℕ → ℝ) (nn : ∀ i, 0 ≤ v i) (m : ℕ) :
    (∑ i ∈ range (m+1), (v i)^2) + 2 * (∑ i ∈ range m, v i * v (i+1)) ≤
      (∑ i ∈ range (m+1), v i)^2 := by
  induction m with
  | zero => simp
  | succ m ih =>
    have g : v m ≤ ∑ i ∈ range (m+1), v i :=
      single_le_sum (fun i _ => nn i) (mem_range.mpr (by omega))
    rw [sum_range_succ (fun i => (v i)^2) (m+1),
      sum_range_succ (fun i => v i * v (i+1)) m, sum_range_succ v (m+1)]
    linarith only [ih,mul_le_mul_of_nonneg_right g (nn (m+1))]

theorem telescope (x : ℕ → ℝ) (a b : ℕ) (le : a ≤ b) (m : ℕ) :
    (∑ i ∈ range m, flow x a b i) = x (min m a) - x (min m b) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [sum_range_succ,ih]
    by_cases t : m < a
    · simp [flow,show ¬a ≤ m by omega,min_eq_left (show m+1 ≤ a by omega),
        min_eq_left (show m+1 ≤ b by omega),min_eq_left (show m ≤ a by omega),
        min_eq_left (show m ≤ b by omega)]
    by_cases s : m < b
    · rw [min_eq_right (show a ≤ m by omega),min_eq_left (show m ≤ b by omega),
        min_eq_right (show a ≤ m+1 by omega), min_eq_left (show m+1 ≤ b by omega)]
      rw [flow,ite_eq_left ⟨by omega,s⟩,gap]; ring
    · simp [flow,s,min_eq_right (show a ≤ m by omega),min_eq_right (show b ≤ m by omega),
        min_eq_right (show a ≤ m+1 by omega), min_eq_right (show b ≤ m+1 by omega)]

def through (p : ℕ → ℕ) (x : ℕ → ℝ) (i j : ℕ) :=
  flow x (min i (p i)) (max i (p i)) j

variable {x : ℕ → ℝ} {p : ℕ → ℕ} {n : ℕ}

theorem positive (hx : Antitone x) (p : ℕ → ℕ) (i j : ℕ) : 0 ≤ through p x i j := by
  unfold through flow
  split
  · exact sub_nonneg.mpr (hx (by omega))
  · exact le_rfl

theorem truncated (hx : Antitone x) (p : ℕ → ℕ) (i : ℕ) :
    (∑ j ∈ range 9, (through p x i j)^2) +
      2 * (∑ j ∈ range 8, through p x i j * through p x i (j+1)) ≤ (x i-x (p i))^2 := by
  refine le_trans (band (through p x i) (positive hx p i) 8) ?_
  let a := min i (p i)
  let b := max i (p i)
  have le : a ≤ b := (min_le_left _ _).trans (le_max_left _ _)
  have e : (x i-x (p i))^2 = (x a-x b)^2 := by
    unfold a b
    rcases le_total i (p i) with h|h
    · rw [min_eq_left h,max_eq_right h]
    · rw [min_eq_right h,max_eq_left h]; ring
  change (∑ j ∈ range 9, flow x a b j)^2 ≤ _
  rw [telescope x a b le,e]
  apply pow_le_pow_left₀ (sub_nonneg.mpr (hx (min_le_min_left 9 le)))
  by_cases h : 9 < a
  · rw [min_eq_left (show 9 ≤ a by omega),min_eq_left (show 9 ≤ b by omega),sub_self]
    exact sub_nonneg.mpr (hx le)
  · rw [min_eq_right (show a ≤ 9 by omega)]
    exact sub_le_sub_left (hx (min_le_right 9 b)) _

/-- No prefix of size one through nine is closed in either direction. -/
def Crossings (n : ℕ) (p : ℕ → ℕ) : Prop :=
  ∀ j < 9, (∃ i ∈ range n, i ≤ j ∧ j < p i) ∧ (∃ i ∈ range n, p i ≤ j ∧ j < i)

/-- A relabelled permutation without invariant prefixes of lengths 1 through 9
crosses each such prefix both ways. Longer cycles suffice, but are not required. -/
theorem of_permutation (hn : 10 ≤ n) (perm : Set.InjOn p (range n))
    (onto : (range n).image p = range n)
    (open_prefix : ∀ j < 9, (range (j+1)).image p ≠ range (j+1)) : Crossings n p := by
  intro j hj
  let S := range (j+1)
  have sub : S ⊆ range n := range_mono (by omega)
  have eq : #(S.image p) = #S := card_image_of_injOn (perm.mono sub)
  have out : ¬ S.image p ⊆ S := fun s => open_prefix j hj (eq_of_subset_of_card_le s eq.ge)
  have inn : ¬ S ⊆ S.image p := fun s => open_prefix j hj (eq_of_subset_of_card_le s eq.le).symm
  constructor
  · obtain ⟨z,hz,m⟩ := not_subset.mp out
    obtain ⟨i,hi,rfl⟩ := mem_image.mp hz
    have a := mem_range.mp hi
    have b : ¬ p i < j+1 := fun e => m (mem_range.mpr e)
    exact ⟨i,sub hi,by omega,by omega⟩
  · obtain ⟨z,hz,m⟩ := not_subset.mp inn
    have h : z ∈ (range n).image p := by rw [onto]; exact sub hz
    obtain ⟨i,hi,rfl⟩ := mem_image.mp h
    have a := mem_range.mp hz
    have b : ¬ i < j+1 := fun e => m (mem_image.mpr ⟨i,mem_range.mpr e,rfl⟩)
    exact ⟨i,hi,by omega,by omega⟩

theorem crossing (c : Crossings n p) (x : ℕ → ℝ) (j : ℕ) (hj : j < 9) :
    2 * (gap x j)^2 ≤ ∑ i ∈ range n, (through p x i j)^2 := by
  obtain ⟨⟨i,hi,il,ir⟩,⟨k,hk,kl,kr⟩⟩ := c j hj
  have sub : ({i,k} : Finset ℕ) ⊆ range n := by
    intro v hv
    simp only [mem_insert,mem_singleton] at hv
    rcases hv with rfl | rfl
    · exact hi
    · exact hk
  refine le_trans ?_ (sum_le_sum_of_subset_of_nonneg sub (fun _ _ _ => sq_nonneg _))
  rw [sum_pair (show i ≠ k by omega)]
  have a : through p x i j = gap x j := ite_eq_left (by omega)
  have b : through p x k j = gap x j := ite_eq_left (by omega)
  rw [a,b,two_mul]

theorem skip (c : Crossings n p) (hx : Antitone x) (j : ℕ) (hj : j < 8) :
    gap x j * gap x (j+1) ≤ ∑ i ∈ range n, through p x i j * through p x i (j+1) := by
  obtain ⟨v,hv,vl,vr⟩ := (c j (by omega)).2
  obtain ⟨u,hu,ul,ur⟩ := (c (j+1) (by omega)).1
  have e : ∃ i ∈ range n, min i (p i) ≤ j ∧ j+1 < max i (p i) := by
    by_cases h : j+1 < v
    · exact ⟨v,hv,by omega,by omega⟩
    have : u ≠ v := by intro eq; subst u; omega
    exact ⟨u,hu,by omega,by omega⟩
  obtain ⟨i,hi,l,r⟩ := e
  refine le_trans ?_ (single_le_sum (f := fun t => through p x t j * through p x t (j+1))
    (fun t _ => mul_nonneg (positive hx p t j) (positive hx p t (j+1))) hi)
  have a : through p x i j = gap x j := ite_eq_left (by omega)
  have b : through p x i (j+1) = gap x (j+1) := ite_eq_left (by omega)
  rw [a,b]

theorem gradient (c : Crossings n p) (hx : Antitone x) :
    grad x ≤ ∑ i ∈ range n, (x i-x (p i))^2 := by
  have t := sum_le_sum (s := range n) (fun i _ => truncated hx p i)
  rw [sum_add_distrib,← mul_sum,sum_comm, sum_comm (s:=range n) (t:=range 8)] at t
  have a := sum_le_sum (s := range 9) (fun j hj => crossing c x j (mem_range.mp hj))
  have b := sum_le_sum (s := range 8) (fun j hj => skip c hx j (mem_range.mp hj))
  have e : grad x = (∑ j ∈ range 9, 2*(gap x j)^2) +
      2 * (∑ j ∈ range 8, gap x j * gap x (j+1)) := by
    norm_num [grad,gap,sum_range_succ]
    ring
  rw [e]
  linarith only [a,b,t]

#print axioms truncated
#print axioms of_permutation
#print axioms crossing
#print axioms skip
#print axioms gradient
end
end Queens.Fourier171
