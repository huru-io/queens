import Std

namespace Queens.SparseOrderChain

/-- A strict chain of length n given by its row and column rank functions. -/
def Strict (n : Nat) (f : Nat → Nat) : Prop :=
  ∀ i j, i < j → j < n → f i < f j

def ChainBound (a b D : Nat) (W : Nat → Nat → Nat) : Prop :=
  ∀ p : List (Nat × Nat), (∀ x ∈ p, x.1 < a ∧ x.2 < b) →
    p.Pairwise (fun x y => x.1 < y.1 ∧ x.2 < y.2) →
    (p.map (fun x => W x.1 x.2)).sum ≤ D

private theorem grow {F : Nat → Nat} {m i j : Nat}
    (step : ∀ x, x < m → F x ≤ F (x+1)) (h : i ≤ j) (hj : j ≤ m) : F i ≤ F j := by
  induction j with
  | zero =>
    have : i = 0 := by omega
    simp [this]
  | succ j ih =>
    by_cases he : i = j+1
    · simp [he]
    exact Nat.le_trans (ih (by omega) (by omega)) (step j (by omega))

/-- A prefix potential needs just two monotonicity checks and one diagonal step per cell. -/
theorem of_potential {a b D : Nat} {W : Nat → Nat → Nat} (P : Nat → Nat → Nat)
    (row : ∀ i j, i < a → j ≤ b → P i j ≤ P (i+1) j)
    (col : ∀ i j, i ≤ a → j < b → P i j ≤ P i (j+1))
    (diag : ∀ i j, i < a → j < b → P i j + W i j ≤ P (i+1) (j+1))
    (cap : P a b ≤ D) : ChainBound a b D W := by
  have mono : ∀ i j u v, i ≤ u → j ≤ v → u ≤ a → v ≤ b → P i j ≤ P u v := by
    intro i j u v hi hj hu hv
    exact Nat.le_trans
      (grow (F := fun x => P x j) (fun x hx => row x j hx (by omega)) hi hu)
      (grow (F := fun y => P u y) (fun y hy => col u y hu hy) hj hv)
  intro p bounds chain
  suffices ∀ u v, u ≤ a → v ≤ b → (∀ x ∈ p, u ≤ x.1 ∧ v ≤ x.2) →
      P u v + (p.map (fun x => W x.1 x.2)).sum ≤ D by
    have := this 0 0 (by omega) (by omega) (by simp)
    omega
  induction p with
  | nil =>
    intro u v hu hv _
    simpa using Nat.le_trans (mono u v a b hu hv (by omega) (by omega)) cap
  | cons x xs ih =>
    intro u v hu hv low
    have high := bounds x (by simp)
    have h := low x (by simp)
    have hx := mono u v x.1 x.2 h.1 h.2 (by omega) (by omega)
    have hw := diag x.1 x.2 high.1 high.2
    have hp := List.pairwise_cons.mp chain
    have ht := ih (fun y hy => bounds y (List.mem_cons_of_mem _ hy)) hp.2
      (x.1+1) (x.2+1) high.1 high.2 (fun y hy => hp.1 y hy)
    rw [List.map_cons, List.sum_cons]
    omega

def total (n : Nat) (w : Nat → Nat) := ((List.range n).map w).sum

private theorem total_succ (n : Nat) (w : Nat → Nat) :
    total (n+1) w = total n w + w n := by simp [total, List.range_succ]

private theorem total_add (n : Nat) (f g : Nat → Nat) :
    total n (fun i => f i + g i) = total n f + total n g := by
  induction n with
  | zero => simp [total]
  | succ n ih => rw [total_succ, ih, total_succ, total_succ]; omega

private theorem total_le (n : Nat) (w : Nat → Nat) (D : Nat)
    (h : ∀ i, i < n → w i ≤ D) : total n w ≤ n * D := by
  induction n with
  | zero => simp [total]
  | succ n ih =>
    rw [total_succ, Nat.succ_mul]
    exact Nat.add_le_add (ih fun i hi => h i (by omega)) (h n (by omega))

private theorem single (n t z : Nat) (ht : t < n) :
    total n (fun i => if t = i then z else 0) = z := by
  induction n with
  | zero => omega
  | succ n ih =>
    rw [total_succ]
    by_cases h : t = n
    · have h0 := total_le n (fun i => if t = i then z else 0) 0
        (by intro i hi; simp [show t ≠ i by omega])
      rw [ite_eq_left h]
      omega
    · rw [ite_eq_right h, ih (by omega), Nat.add_zero]

def marked (xs : List Nat) (k r : Nat) := xs.filter fun i => i % k == r

theorem partition_sum (xs : List Nat) (w : Nat → Nat) (k : Nat) (hk : 0 < k) :
    (xs.map w).sum = total k (fun r => ((marked xs k r).map w).sum) := by
  induction xs with
  | nil =>
    have h0 := total_le k (fun _ => 0) 0 (fun _ _ => Nat.le_refl 0)
    simp [marked]
    omega
  | cons i xs ih =>
    have split : (fun r => ((marked (i::xs) k r).map w).sum) =
        (fun r => (if i % k = r then w i else 0) + ((marked xs k r).map w).sum) := by
      funext r
      by_cases h : i % k = r <;> simp [marked, h]
    rw [split, total_add k (fun r => if i % k = r then w i else 0)
          (fun r => ((marked xs k r).map w).sum),
        single k _ _ (Nat.mod_lt i hk), List.map_cons, List.sum_cons, ih]

theorem strict_gap {n i j : Nat} {f : Nat → Nat} (hf : Strict n f)
    (hij : i ≤ j) (hj : j < n) : f i + (j-i) ≤ f j := by
  induction j with
  | zero => have : i = 0 := by omega
            simp [this]
  | succ j ih =>
    by_cases h : i = j+1
    · simp [h]
    have h₁ := ih (by omega) (by omega)
    have h₂ := hf j (j+1) (by omega) hj
    omega

theorem coarse_strict {n i j k : Nat} {f : Nat → Nat} (hk : 0 < k)
    (hf : Strict n f) (hij : i < j) (hj : j < n) (he : i % k = j % k) :
    f i / k < f j / k := by
  have hi' := Nat.div_add_mod i k
  have hj' := Nat.div_add_mod j k
  have hdiv := Nat.lt_of_mul_lt_mul_left (show k*(i/k) < k*(j/k) by omega)
  have hs := Nat.mul_le_mul_left k (show i/k + 1 ≤ j/k from hdiv)
  rw [Nat.mul_succ] at hs
  have hg := strict_gap hf (Nat.le_of_lt hij) hj
  have h := Nat.div_le_div_right (c := k) (show f i + k ≤ f j by omega)
  rw [Nat.add_div_right _ hk] at h
  exact h

theorem inflate {a b D k n : Nat} {W : Nat → Nat → Nat} {f g : Nat → Nat}
    (hc : ChainBound a b D W) (hk : 0 < k)
    (hf : Strict n f) (hg : Strict n g)
    (hb : ∀ i, i < n → f i < a*k ∧ g i < b*k) :
    total n (fun i => W (f i / k) (g i / k)) ≤ k * D := by
  unfold total
  rw [partition_sum _ _ k hk]
  apply total_le
  intro r _
  let xs := marked (List.range n) k r
  have mem : ∀ i ∈ xs, i < n ∧ i % k = r := by
    simp [xs, marked]
  let point := fun i => (f i / k, g i / k)
  have bounds : ∀ x ∈ xs.map point, x.1 < a ∧ x.2 < b := by
    intro x hx
    obtain ⟨i, hi, rfl⟩ := List.mem_map.mp hx
    have h := hb i (mem i hi).1
    exact ⟨(Nat.div_lt_iff_lt_mul hk).mpr h.1, (Nat.div_lt_iff_lt_mul hk).mpr h.2⟩
  have chain : (xs.map point).Pairwise (fun x y => x.1 < y.1 ∧ x.2 < y.2) := by
    rw [List.pairwise_map]
    have increasing : xs.Pairwise (· < ·) := List.pairwise_lt_range.filter _
    apply increasing.imp_of_mem
    intro i j hi hj hij
    have he := (mem i hi).2.trans (mem j hj).2.symm
    exact ⟨coarse_strict hk hf hij (mem j hj).1 he, coarse_strict hk hg hij (mem j hj).1 he⟩
  simpa only [List.map_map, Function.comp_def, point, xs] using hc _ bounds chain

theorem reflected_block {b k j : Nat} (hk : 0 < k) (hj : j < b*k) :
    (b*k-1-j)/k = b-1-j/k := by
  have hn := Nat.zero_le (j/k)
  have hd := (Nat.div_lt_iff_lt_mul hk).mpr hj
  have hmod := Nat.mod_lt j hk
  have h := Nat.div_add_mod j k
  rw [Nat.mul_comm k (j/k)] at h
  have split : (b-1-j/k)*k + (j/k)*k = (b-1)*k := by
    rw [← Nat.add_mul, Nat.sub_add_cancel (show j/k ≤ b-1 by omega)]
  have hb : b*k = (b-1)*k+k := by
    rw [← Nat.succ_mul, show (b-1).succ = b by omega]
  rw [show b*k-1-j = (b-1-j/k)*k + (k-1-j%k) by omega, Nat.add_comm,
      Nat.add_mul_div_right _ _ hk, Nat.div_eq_of_lt (show k-1-j%k < k by omega),
      Nat.zero_add]

def reflect (b : Nat) (W : Nat → Nat → Nat) := fun i j => W i (b-1-j)

theorem reflect_bound {a b D : Nat} {W : Nat → Nat → Nat}
    (hc : ChainBound a b D W)
    (sym : ∀ i j, i < a → j < b → W i (b-1-j) = W i j) :
    ChainBound a b D (reflect b W) := by
  intro p bounds chain
  have eq : p.map (fun x => reflect b W x.1 x.2) = p.map (fun x => W x.1 x.2) := by
    apply List.map_congr_left
    intro x hx
    exact sym x.1 x.2 (bounds x hx).1 (bounds x hx).2
  rw [eq]
  exact hc _ bounds chain

theorem inflate_decreasing {a b D k n : Nat} {W : Nat → Nat → Nat} {f g : Nat → Nat}
    (hc : ChainBound a b D (reflect b W)) (hk : 0 < k)
    (hf : Strict n f) (hg : ∀ i j, i < j → j < n → g j < g i)
    (hb : ∀ i, i < n → f i < a*k ∧ g i < b*k) :
    total n (fun i => W (f i / k) (g i / k)) ≤ k * D := by
  let h := fun i => b*k-1-g i
  have hh : Strict n h := by
    intro i j hij hj
    have hi := (hb i (by omega)).2
    have hl := hg i j hij hj
    unfold h
    omega
  have bounds : ∀ i, i < n → f i < a*k ∧ h i < b*k := by
    intro i hi
    have t := hb i hi
    unfold h
    omega
  have eq : total n (fun i => W (f i / k) (g i / k)) =
      total n (fun i => reflect b W (f i / k) (h i / k)) := by
    apply congrArg List.sum
    apply List.map_congr_left
    intro i hi
    have hi' := (hb i (List.mem_range.mp hi)).2
    have hn := Nat.zero_le (g i/k)
    have hd := (Nat.div_lt_iff_lt_mul hk).mpr hi'
    unfold reflect h
    rw [reflected_block hk hi', show b-1-(b-1-g i/k) = g i/k by omega]
  rw [eq]
  exact inflate hc hk hf hh bounds

#print axioms of_potential
#print axioms partition_sum
#print axioms coarse_strict
#print axioms inflate
#print axioms reflect_bound
#print axioms reflected_block
#print axioms inflate_decreasing

end Queens.SparseOrderChain
