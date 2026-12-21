import Queens.Bounds.ThresholdFractional

namespace Queens.Upper15
open ThresholdBound ThresholdAssembly ThresholdFractional ThresholdProduct

variable {b : Nat} {t : Board}

/-- For the explicit construction, the rounding in the ledger goes in the wrong direction. -/
theorem cannot_round_down {n : Nat} (hn : 441 ≤ n) :
    211965 * n < 1000000 * (construction n).length := by
  have lo := (rounding (old n)).2.1
  have h := (assemble (n:=n) (explicit_bound (by omega))).2
  unfold construction
  unfold old at *
  omega

/-- With the decimal rounded up and enough room for all 53 units. -/
theorem decimal {n : Nat} (hn : 61030304 ≤ n) :
    FractionalBlocker n (construction n) ∧
    1000000 * (construction n).length < 211966 * n := by
  obtain ⟨blocked,sz⟩ := explicit_fractional (n:=n) (by omega)
  unfold old at sz
  exact ⟨blocked,by omega⟩

def oldTest (N x : Int) := 3*(N-3*x)^2 - 8*x^2

/-- Rational brackets on the smaller-root branch 0 ≤ x ≤ N/3. -/
theorem brackets :
    0 < F 1000000000 211965119 ∧ F 1000000000 211965120 < 0 ∧
    0 < oldTest 1000000000 215843184 ∧ oldTest 1000000000 215843185 < 0 ∧
    211965120 < (215843184:Int) ∧ 3*(215843185:Int) < 1000000000 :=
  by decide +kernel

theorem compare (N x : Int) : F N x + 144*x^2 = 169*oldTest N x := by
  unfold F oldTest
  grind


def adj (n x : Int) := n*x - x*x

private theorem scalar (n x : Int) (lo : -n < x) (hi : x < n) :
    n * mag x = x*x + adj n (x%n) := by
  unfold mag adj
  split
  · rename_i nonneg
    rw [Int.emod_eq_of_lt nonneg hi]; grind
  · have eq : x%n = x+n := by
      have a := Int.emod_eq_of_lt (show 0 ≤ x+n by omega) (show x+n < n by omega)
      simpa using a
    rw [eq]
    grind

private theorem residue_total (pos : 0 < b) (f : Board)
    (sep : ∀ i ∈ indices b, ∀ j ∈ indices b, i ≠ j → f i % b ≠ f j % b) :
    total b (fun i => adj b (f i % b)) = total b (adj b) := by
  let g : Board := fun i => f i % b
  have nd : ((indices b).map g).Nodup := nd_map sep
  have sub : (indices b).map g ⊆ indices b := by
    intro v hv
    obtain ⟨i,_,rfl⟩ := List.mem_map.mp hv
    exact mem_indices.mpr ⟨Int.emod_nonneg _ (by omega), Int.emod_lt_of_pos _ (by omega)⟩
  have perm : ((indices b).map g).Perm (indices b) := by
    apply (List.perm_ext_iff_of_nodup nd (idx_nd b)).mpr
    intro a
    refine ⟨fun h => sub h,?_⟩
    intro ha
    apply Classical.byContradiction
    intro missing
    have long := (List.nodup_cons.mpr ⟨missing,nd⟩).length_le_of_subset
      (show a::(indices b).map g ⊆ indices b from
        fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (fun k => sub k))
    simp at long
    omega
  simpa only [total,g,List.map_map,Function.comp_def] using perm_total (adj b) perm

private theorem axis (pos : 0 < b) (f : Board) (range : Centered b f)
    (sep : ∀ i ∈ indices b, ∀ j ∈ indices b, i ≠ j → f i % b ≠ f j % b) :
    (b:Int)*mass b f = total b (fun i => f i*f i) + total b (adj b) := by
  have scale := total_linear b (fun i => mag (f i)) f b 0 0
  simp at scale
  unfold mass
  rw [← scale,total_congr (fun i h => scalar b (f i) (range.2 i h).1 (range.2 i h).2),
    sum_add,residue_total pos f sep]

private theorem squares (n : Nat) :
    6*total n (fun i => i*i) = (n:Int)*(n-1:Int)*(2*(n:Int)-1) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [total_append,Int.natCast_succ]
    have h : total 1 (fun i => ((n:Int)+i)*(n+i)) = (n:Int)*n := by
      simp [total,indices]
    rw [h]
    grind

def centeredTwice (b : Nat) (i : Int) := 2*i*i - 2*((b:Int)-1)*i

private theorem sum_formula (n : Nat) :
    3*(2*total n (centeredTwice n) + n*((n:Int)-1)^2 + 2*total n (adj n)) =
      (n:Int)*(2*((n:Int)*n-1)) := by
  have h := total_linear n (fun i => i*i) id 2 (-2*((n:Int)-1)) 0
  have h' := total_linear n id (fun i => i*i) n (-1) 0
  have e : centeredTwice n = fun i => 2*(i*i) + (-2*((n:Int)-1))*id i + 0 := by
    funext i; unfold centeredTwice; simp only [id]; grind
  have e' : adj n = fun i => (n:Int)*id i + (-1)*(i*i) + 0 := by
    funext i; unfold adj; simp only [id]; grind
  rw [e,h,e',h']
  have a := squares n
  have b := index_sum n
  grind

theorem universal (pos : 0 < b) (sol : Solution b t) (sep : Separated b t) :
    3*energy b t = 2*((b:Int)*b-1) := by
  have eq (i : Int) (hi : i ∈ indices b) (j : Int) (hj : j ∈ indices b) (ne : i ≠ j) :=
    sep i j (mem_indices.mp hi).1 (mem_indices.mp hi).2
      (mem_indices.mp hj).1 (mem_indices.mp hj).2 ne
  have s := axis pos (minus t) (centered sol).1
    (fun i hi j hj ne => (eq i hi j hj ne).2.2)
  have u := axis pos (plus b t) (centered sol).2 (by
    intro i hi j hj ne e
    have same := Int.emod_eq_emod_iff_emod_sub_eq_zero.mp e
    apply (eq i hi j hj ne).2.1
    apply Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr
    unfold plus at same
    rw [show i+t i-(j+t j) = i+t i-((b:Int)-1)-(j+t j-((b:Int)-1)) by omega]
    exact same)
  have para :
      total b (fun i => minus t i * minus t i) +
      total b (fun i => plus b t i * plus b t i) =
      2*total b (centeredTwice b) + b*((b:Int)-1)^2 := by
    have h := total_linear b (centeredTwice b) (fun i => centeredTwice b (t i)) 1 1
      (((b:Int)-1)^2)
    rw [columns sol] at h
    rw [← sum_add]
    apply Eq.trans _ (h.trans (by omega))
    apply total_congr
    intro i _
    unfold centeredTwice minus plus
    grind
  apply Int.eq_of_mul_eq_mul_left (a:=(b:Int)) (by omega)
  rw [← Int.mul_assoc, Int.mul_comm (b:Int) 3,Int.mul_assoc]
  change 3*((b:Int)*(mass b (minus t) + mass b (plus b t))) = _
  rw [Int.mul_add,s,u,← sum_formula]
  omega

theorem any_product (pos : 0 < b) (sol : Solution b t) (sep : Separated b t) :
    Solution ↑(13*b) (product b coarse t) ∧
      3*energy (13*b) (product b coarse t) = 320*(b:Int)*b-2 := by
  refine ⟨product_solution (q:=13) pos coarse_solution sol sep,?_⟩
  rw [product_energy sol]
  have e := universal pos sol sep
  grind

/-- Every admissible size, including the least rule, lies above the
literal rounded-down threshold. This is a statement about this sizing rule. -/
theorem size_limit {n : Nat} {c : Int} (ok : admissible (old n) c) :
    211965*(n:Int) < 1000000*(13*c) := by
  obtain ⟨hc,_,test⟩ := ok
  let x := 13*c-1
  let N := old n
  have hx : 0 < x := by unfold x; omega
  apply Int.lt_of_not_ge
  intro le
  have h : 364105*x < 211965*(N-3*x) := by unfold N old x; omega
  have p : 0 < N-3*x := by omega
  have sq := Int.mul_le_mul (Int.le_of_lt h) (Int.le_of_lt h) (by omega) (by omega)
  have id :
      211965^2 * F N x =
        507*((211965*(N-3*x))*(211965*(N-3*x)) - (364105*x)*(364105*x)) +
        (507*364105^2 - 1496*211965^2)*x^2 := by unfold F; grind
  have z : 0 < x^2 := Int.pow_pos hx
  change N-3*x ≤ 0 ∨ F N x ≤ 0 at test
  omega

theorem middle {n : Nat} (large : 441 ≤ n) :
    amount n (choose (old n)) < 0 ∧
    ∀ c, least (old n) c → amount n c < 0 :=
  ⟨(explicit_bound (by omega)).negative, fun _ h => (least_bound (by omega) h).negative⟩

#print axioms size_limit
#print axioms middle
#print axioms universal
#print axioms any_product
#print axioms brackets
#print axioms compare
#print axioms cannot_round_down
#print axioms decimal
end Queens.Upper15
