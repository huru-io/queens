import Queens.Bounds.Queens

namespace Queens.ThresholdProduct

def coarse : Board := fun i =>
  ([0,11,5,7,10,4,2,9,3,6,8,12,1] : List Int)[i.toNat]?.getD 0

theorem coarse_solution : Solution 13 coarse := by
  have check : (∀ i ∈ indices 13, coarse i ∈ indices 13) ∧
      (∀ i ∈ indices 13, ∀ j ∈ indices 13, i ≠ j → Safe i (coarse i) j (coarse j)) := by
    unfold Safe
    decide +kernel
  exact ⟨fun i l h => mem_indices.mp (check.1 i (mem_indices.mpr ⟨l,h⟩)),
    fun i j l h a b => check.2 _ (mem_indices.mpr ⟨l,h⟩) _ (mem_indices.mpr ⟨a,b⟩)⟩

def product (b : Nat) (p t : Board) := lift b t (fun _ => p)

variable {b q : Nat} {p t : Board}

theorem product_solution (pos : 0 < b) (big : Solution q p)
    (fine : Solution b t) (sep : Separated b t) :
    Solution ↑(q*b) (product b p t) := by
  have size (a : Int) (lo : 0 ≤ a) (hi : a < b) : count (↑(q*b)) b a = q := by
    unfold count
    rw [Int.natCast_mul]
    have eq : ((q:Int)*b - 1 - a) / b = (q:Int)-1 := by
      rw [Int.ediv_eq_iff_of_pos (by omega : 0 < (b:Int)),Int.sub_mul,Int.one_mul]
      omega
    omega
  apply lift_solution (by omega) sep
  · intro a lo hi
    obtain ⟨l,h⟩ := fine.1 a lo hi
    exact ⟨l,h,(size _ lo hi).trans (size _ l h).symm⟩
  · intro a lo hi
    rw [size a lo hi]
    exact big

theorem concrete_solution (pos : 0 < b) (mod6 : b%6 = 1 ∨ b%6 = 5) :
    Solution ↑(13*b) (product b coarse (line b 1)) := by
  have hp : 0 < (b:Int) := by omega
  have hm : (b:Int)%6 = 1 ∨ (b:Int)%6 = 5 := by omega
  exact product_solution (q := 13) pos coarse_solution
    (slope_two hp hm 1) (separated_line hp hm 1)

def total (n : Nat) (f : Board) := ((indices n).map f).sum

def mag (x : Int) := if 0 ≤ x then x else -x

def minus (f : Board) (i : Int) := i - f i
def plus (n : Nat) (f : Board) (i : Int) := i + f i - ((n:Int)-1)
def energy (n : Nat) (f : Board) :=
  total n (fun i => mag (minus f i)) + total n (fun i => mag (plus n f i))

theorem total_congr {f g : Board} (h : ∀ i ∈ indices b, f i = g i) :
    total b f = total b g := congrArg List.sum (List.map_congr_left h)

theorem total_append (n m : Nat) (f : Board) :
    total (n+m) f = total n f + total m (fun i => f (n+i)) := by
  simp [total,indices,List.range_add,List.map_map,Function.comp_def]

private theorem succ (n : Nat) (f : Board) :
    total (n+1) f = total n f + f n := by
  rw [total_append]
  simp [total,indices]

theorem total_linear (n : Nat) (f g : Board) (r s a : Int) :
    total n (fun i => r * f i + s * g i + a) =
      r * total n f + s * total n g + n*a := by
  induction n with
  | zero => simp [total,indices]
  | succ n ih =>
    rw [succ,ih,succ,succ,Int.natCast_succ]
    grind

theorem index_sum (n : Nat) : 2*total n id = (n:Int)*(n-1 : Int) := by
  induction n with
  | zero => rfl
  | succ n ih =>
    rw [succ,Int.natCast_succ]
    simp only [id]
    grind

theorem perm_sum (sol : Solution b t) : total b t = total b id := by
  have nd : (indices b).Nodup :=
    List.pairwise_map.mpr (List.nodup_range.imp fun h e => h (by omega))
  have used : ((indices b).map t).Nodup := by
    apply List.pairwise_map.mpr
    apply nd.imp_of_mem
    intro i j hi hj ne
    obtain ⟨li,ui⟩ := mem_indices.mp hi
    obtain ⟨lj,uj⟩ := mem_indices.mp hj
    exact (sol.2 i j li ui lj uj ne).1
  have sub : (indices b).map t ⊆ indices b := by
    intro a ha
    obtain ⟨i,hi,rfl⟩ := List.mem_map.mp ha
    obtain ⟨li,ui⟩ := mem_indices.mp hi
    exact mem_indices.mpr (sol.1 _ li ui)
  have perm : ((indices b).map t).Perm (indices b) := by
    apply (List.perm_ext_iff_of_nodup used nd).mpr
    intro a
    refine ⟨fun h => sub h,?_⟩
    intro ha
    apply Classical.byContradiction
    intro missing
    have long := (List.nodup_cons.mpr ⟨missing,used⟩).length_le_of_subset
      (show a::(indices b).map t ⊆ indices b from
        fun _ h => (List.mem_cons.mp h).elim (fun e => e ▸ ha) (fun k => sub k))
    simp at long
    omega
  have same {xs ys : List Int} (h : xs.Perm ys) : xs.sum = ys.sum := by
    induction h with
    | nil => rfl
    | cons _ _ ih => simp [ih]
    | swap => simp only [List.sum_cons]; omega
    | trans _ _ a b => exact a.trans b
  simpa [total] using same perm

def Centered (b : Nat) (d : Board) :=
  total b d = 0 ∧ ∀ i ∈ indices b, -(b:Int) < d i ∧ d i < b

theorem centered (sol : Solution b t) : Centered b (minus t) ∧ Centered b (plus b t) := by
  have a : total b (minus t) = 0 := by
    have h := total_linear b id t 1 (-1) 0
    rw [perm_sum sol] at h
    unfold minus
    rw [show 1 * total b id + -1 * total b id + b * (0:Int) = 0 by omega] at h
    simpa [Int.sub_eq_add_neg] using h
  have c : total b (plus b t) = 0 := by
    have h := total_linear b id t 1 1 (-((b:Int)-1))
    rw [perm_sum sol] at h
    have z := index_sum b
    have e : 1 * total b id + 1 * total b id + b * (-((b:Int)-1)) = 0 := by grind
    rw [e] at h
    unfold plus
    simpa [Int.sub_eq_add_neg] using h
  have range (i : Int) (hi : i ∈ indices b) :
      -(b:Int) < minus t i ∧ minus t i < b ∧ -(b:Int) < plus b t i ∧ plus b t i < b := by
    obtain ⟨l,u⟩ := mem_indices.mp hi
    have := sol.1 i l u
    unfold minus plus
    omega
  exact ⟨⟨a,fun i h => ⟨(range i h).1,(range i h).2.1⟩⟩,⟨c,fun i h => (range i h).2.2⟩⟩

theorem block_abs {d : Board} {h : Int} (fine : Centered b d) (nonzero : h ≠ 0) :
    total b (fun i => mag (b*h + d i)) = (b:Int)*b*mag h := by
  let s : Int := if 0 ≤ h then 1 else -1
  have point (i : Int) (hi : i ∈ indices b) :
      mag (b*h + d i) = s*d i + 0*d i + b*mag h := by
    have bounds := fine.2 i hi
    by_cases pos : 0 ≤ h
    · have z := Int.mul_le_mul_of_nonneg_left (show 1 ≤ h by omega) (Int.natCast_nonneg b)
      have plus : 0 ≤ b*h + d i := by omega
      simp [s,mag,plus,pos]
      omega
    · have z := Int.mul_le_mul_of_nonneg_left (show h ≤ -1 by omega) (Int.natCast_nonneg b)
      have neg : ¬ 0 ≤ b*h + d i := by omega
      simp [s,mag,neg,pos]
      grind
  rw [total_congr point,total_linear,fine.1]
  grind

theorem block_all {d : Board} (fine : Centered b d) (h : Int) :
    total b (fun i => mag (b*h + d i)) =
     (b:Int)*b*mag h + total b (fun i => mag (d i)) * (if h = 0 then 1 else 0) := by
  by_cases zero : h = 0
  · subst h
    simp [mag]
  · rw [block_abs fine zero]
    simp [zero]

theorem split_total (q b : Nat) (f : Board) :
    total (q*b) f = total q (fun j => total b (fun i => f (b*j+i))) := by
  induction q with
  | zero => simp [total,indices]
  | succ q ih =>
    rw [Nat.succ_mul,total_append,ih,succ q,Int.natCast_mul,Int.mul_comm (q:Int)]

theorem product_at (j : Int) {i : Int} (hi : i ∈ indices b) :
    product b p t (b*j+i) = t i + b * p j := by
  obtain ⟨l,h⟩ := mem_indices.mp hi
  unfold product lift
  rw [Int.mul_add_emod_self_left,Int.emod_eq_of_lt l h,
    Int.mul_add_ediv_left _ _ (by omega),Int.ediv_eq_zero_of_lt l h,Int.add_zero]

def mass (q : Nat) (a : Board) := total q (fun j => mag (a j))
def zeros (q : Nat) (a : Board) := total q (fun j => if a j = 0 then 1 else 0)

theorem axis_energy {a d f : Board} (fine : Centered b d)
    (labels : ∀ j ∈ indices q, ∀ i ∈ indices b, f (b*j+i) = b*a j+d i) :
    mass (q*b) f = (b:Int)*b*mass q a + mass b d * zeros q a := by
  unfold mass zeros
  rw [split_total]
  have eq (j : Int) (hj : j ∈ indices q) :
      total b (fun i => mag (f (b*j+i))) =
        (b:Int)*b*mag (a j) + total b (fun i => mag (d i)) * (if a j = 0 then 1 else 0) + 0 := by
    rw [Int.add_zero,← block_all fine]
    exact total_congr (fun i hi => congrArg mag (labels _ hj _ hi))
  rw [total_congr eq]
  simpa only [Int.mul_zero,Int.add_zero] using
    total_linear q (fun j => mag (a j)) (fun j => if a j = 0 then 1 else 0)
      ((b:Int)*b) (total b (fun i => mag (d i))) 0

theorem coarse_stats :
    mass 13 (minus coarse) + mass 13 (plus 13 coarse) = 106 ∧
    zeros 13 (minus coarse) = 1 ∧ zeros 13 (plus 13 coarse) = 1 := by decide +kernel

theorem product_energy (fine : Solution b t) :
    energy (13*b) (product b coarse t) = 106*(b:Int)*b + energy b t := by
  have h := centered fine
  have a := axis_energy (a := minus coarse) (f := minus (product b coarse t)) (q := 13)
    h.1 (by
      intro j _ i hi
      unfold minus
      rw [product_at j hi]
      grind)
  have c := axis_energy (a := plus 13 coarse) (f := plus (13*b) (product b coarse t)) (q := 13)
    h.2 (by
      intro j _ i hi
      unfold plus
      rw [product_at j hi,Int.natCast_mul]
      grind)
  obtain ⟨s,z1,z2⟩ := coarse_stats
  change mass _ _ + mass _ _ = _ + (mass _ _ + mass _ _)
  rw [a,c,z1,z2]
  grind

def fineCost (k : Nat) : Board :=
  let b := 6*k+1
  let t := line b 1
  fun i => mag (minus t i) + mag (plus b t i)

theorem fine_slope (k : Nat) (i : Int) (lo : 0 ≤ i) (hi : i ≤ 6*k) :
    line ↑(6*k+1 : Nat) 1 i = if i < 3*k then 2*i+1 else 2*i-6*k := by
  unfold line
  have pos : 0 < (↑(6*k+1 : Nat) : Int) := by omega
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · have div : (2*i+1) / ↑(6*k+1 : Nat) = 1 := by
      rw [Int.ediv_eq_iff_of_pos pos,Int.one_mul]
      omega
    have eq := Int.emod_add_mul_ediv (2*i+1) ↑(6*k+1 : Nat)
    rw [div,Int.mul_one] at eq
    omega

theorem fine_cost (k : Nat) (i : Int) (lo : 0 ≤ i) (hi : i ≤ 6*k) :
    fineCost k i =
      if i < 2*k then 6*k-2*i
      else if i < 3*k then 4*i+2-6*k
      else if i < 4*k then 18*k-4*i
      else 2*i-6*k := by
  simp only [fineCost,minus,plus,fine_slope k i lo hi,mag]
  by_cases h : i < 3*k <;> simp only [h, ↓reduceIte] <;> repeat first | omega | split

theorem sum_line (n : Nat) (f : Board) (a c : Int)
    (point : ∀ i ∈ indices n, f i = a*i+c) :
    2*total n f = a*n*((n:Int)-1) + 2*n*c := by
  have linear := total_linear n id id a 0 c
  have eq : total n f = total n (fun i => a*id i+0*id i+c) :=
    total_congr (fun i hi => by simp [point i hi])
  rw [eq,linear]
  have h := index_sum n
  grind

theorem fine_energy (k : Nat) :
    energy (6*k+1) (line ↑(6*k+1 : Nat) 1) = 24*(k:Int)*k+8*k := by
  let n := 6*k+1
  let t := line n 1
  have e : energy n t = total n (fineCost k) := by
    have both := total_linear n (fun i => mag (minus t i)) (fun i => mag (plus n t i)) 1 1 0
    simpa [energy,fineCost,n,t] using both.symm
  have a := sum_line (2*k) (fineCost k) (-2) (6*k) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_cost k i l (by omega)]
    split <;> omega)
  have b := sum_line k (fun i => fineCost k (↑(2*k : Nat)+i)) 4 (2*k+2) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_cost k _ (by omega) (by omega)]
    split <;> first | omega | split <;> omega)
  have c := sum_line k (fun i => fineCost k (↑(2*k+k : Nat)+i)) (-4) (6*k) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_cost k _ (by omega) (by omega)]
    split <;> first | omega | split <;> first | omega | split <;> omega)
  have d := sum_line (2*k+1) (fun i => fineCost k (↑(2*k+k+k : Nat)+i)) 2 (2*k) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_cost k _ (by omega) (by omega)]
    split <;> first | omega | split <;> first | omega | split <;> omega)
  change energy n t = _
  rw [e,show n = (2*k+k+k)+(2*k+1) by unfold n; omega,
    total_append,total_append (2*k+k) k,total_append (2*k) k]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at a b c d ⊢
  grind

theorem product_formula (k : Nat) :
    let b := 6*k+1
    let f := product b coarse (line b 1)
    Solution ↑(13*b) f ∧ 3*energy (13*b) f = 320*(b:Int)*b-2 := by
  dsimp only
  have fine := slope_two (n := ↑(6*k+1 : Nat)) (by omega) (by omega) 1
  refine ⟨concrete_solution (by omega) (by omega),?_⟩
  rw [product_energy fine,fine_energy]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one]
  grind

theorem energy_reduction (k : Nat) :
    let b := 6*k+1
    let m := 13*b
    let f := product b coarse (line b 1)
    2*((m:Int)*m-1) - 3*energy m f = 18*(b:Int)*b := by
  dsimp only
  rw [(product_formula k).2]
  simp only [Int.natCast_mul]
  grind

def fineCostFive (k : Nat) : Board :=
  let b := 6*k+5
  let t := line b 1
  fun i => mag (minus t i) + mag (plus b t i)

theorem fine_slopeFive (k : Nat) (i : Int) (lo : 0 ≤ i) (hi : i ≤ 6*k+4) :
    line ↑(6*k+5 : Nat) 1 i = if i < 3*k+2 then 2*i+1 else 2*i-6*k-4 := by
  unfold line
  have pos : 0 < (↑(6*k+5 : Nat) : Int) := by omega
  split
  · exact Int.emod_eq_of_lt (by omega) (by omega)
  · have div : (2*i+1) / ↑(6*k+5 : Nat) = 1 := by
      rw [Int.ediv_eq_iff_of_pos pos,Int.one_mul]
      omega
    have eq := Int.emod_add_mul_ediv (2*i+1) ↑(6*k+5 : Nat)
    rw [div,Int.mul_one] at eq
    omega

theorem fine_costFive (k : Nat) (i : Int) (lo : 0 ≤ i) (hi : i ≤ 6*k+4) :
    fineCostFive k i =
      if i < 2*k+1 then 6*k+4-2*i
      else if i < 3*k+2 then 4*i-2-6*k
      else if i < 4*k+3 then 18*k+12-4*i
      else 2*i-6*k-4 := by
  simp only [fineCostFive,minus,plus,fine_slopeFive k i lo hi,mag]
  by_cases h : i < 3*k+2 <;> simp only [h, ↓reduceIte] <;> repeat first | omega | split

theorem fine_energyFive (k : Nat) :
    energy (6*k+5) (line ↑(6*k+5 : Nat) 1) = 24*(k:Int)*k+40*k+16 := by
  let n := 6*k+5
  let t := line n 1
  have e : energy n t = total n (fineCostFive k) := by
    have both := total_linear n (fun i => mag (minus t i)) (fun i => mag (plus n t i)) 1 1 0
    simpa [energy,fineCostFive,n,t] using both.symm
  have a := sum_line (2*k+1) (fineCostFive k) (-2) (6*k+4) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_costFive k i l (by omega)]
    split <;> omega)
  have b := sum_line (k+1) (fun i => fineCostFive k (↑(2*k+1 : Nat)+i)) 4 (2*k+2) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_costFive k _ (by omega) (by omega)]
    split <;> first | omega | split <;> omega)
  have c := sum_line (k+1) (fun i => fineCostFive k (↑(2*k+1+(k+1) : Nat)+i)) (-4) (6*k+4) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_costFive k _ (by omega) (by omega)]
    split <;> first | omega | split <;> first | omega | split <;> omega)
  have d := sum_line (2*k+2) (fun i => fineCostFive k (↑(2*k+1+(k+1)+(k+1) : Nat)+i)) 2 (2*k+2) (by
    intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    rw [fine_costFive k _ (by omega) (by omega)]
    split <;> first | omega | split <;> first | omega | split <;> omega)
  change energy n t = _
  rw [e,show n = (2*k+1+(k+1)+(k+1))+(2*k+2) by unfold n; omega,
    total_append,total_append (2*k+1+(k+1)) (k+1),total_append (2*k+1) (k+1)]
  simp only [Int.natCast_add,Int.natCast_mul,Int.natCast_one] at a b c d ⊢
  grind

theorem product_formulaFive (k : Nat) :
    let b := 6*k+5
    let f := product b coarse (line b 1)
    Solution ↑(13*b) f ∧ 3*energy (13*b) f = 320*(b:Int)*b-2 := by
  dsimp only
  have fine := slope_two (n := ↑(6*k+5 : Nat)) (by omega) (by omega) 1
  refine ⟨concrete_solution (by omega) (by omega),?_⟩
  rw [product_energy fine,fine_energyFive]
  simp only [Int.natCast_add,Int.natCast_mul]
  grind

theorem energy_reductionFive (k : Nat) :
    let b := 6*k+5
    let m := 13*b
    let f := product b coarse (line b 1)
    2*((m:Int)*m-1) - 3*energy m f = 18*(b:Int)*b := by
  dsimp only
  rw [(product_formulaFive k).2]
  simp only [Int.natCast_mul]
  grind


theorem coprime_formula (b : Nat) (hm : b%6 = 1 ∨ b%6 = 5) :
    let f := product b coarse (line b 1)
    Solution ↑(13*b) f ∧ 3*energy (13*b) f = 320*(b:Int)*b-2 := by
  rcases hm with h|h
  · have eq : b = 6*(b/6)+1 := by omega
    rw [eq]
    exact product_formula _
  · have eq : b = 6*(b/6)+5 := by omega
    rw [eq]
    exact product_formulaFive _

/-- Translate a compact solution without altering its attack geometry. -/
theorem translated {m n offset : Nat} {f : Board}
    (sol : Solution m f) (fits : offset+m ≤ n) :
    (∀ i ∈ indices m, offset+i ∈ indices n ∧ offset+f i ∈ indices n) ∧
    (∀ i ∈ indices m, ∀ j ∈ indices m, i ≠ j →
      Safe (offset+i) (offset+f i) (offset+j) (offset+f j)) := by
  constructor
  · intro i hi
    obtain ⟨l,h⟩ := mem_indices.mp hi
    have := sol.1 i l h
    rw [mem_indices,mem_indices]
    omega
  · intro i hi j hj ne
    obtain ⟨li,ui⟩ := mem_indices.mp hi
    obtain ⟨lj,uj⟩ := mem_indices.mp hj
    have := sol.2 i j li ui lj uj ne
    unfold Safe at *
    omega

#print axioms coarse_solution
#print axioms product_solution
#print axioms concrete_solution
#print axioms centered
#print axioms block_abs
#print axioms axis_energy
#print axioms coarse_stats
#print axioms product_energy
#print axioms fine_cost
#print axioms fine_energy
#print axioms product_formula
#print axioms energy_reduction
#print axioms fine_costFive
#print axioms fine_energyFive
#print axioms product_formulaFive
#print axioms energy_reductionFive
#print axioms coprime_formula
#print axioms translated
end Queens.ThresholdProduct
