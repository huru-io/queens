import Queens.Bounds.Off189.Single

namespace Queens.Connect192
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def active (S : Finset G) : Finset G :=
  (univ.erase 0).filter (fun x => 682/1000 < nu S x)
def excess (S : Finset G) : ℝ := ∑ x ∈ active S, (nu S x - 682/1000)

theorem mem (S : Finset G) (a : G) :
    a ∈ active S ↔ a ≠ 0 ∧ 682/1000 < nu S a := by simp [active]

theorem sym (S : Finset G) (a : G) : nu S (-a) = nu S a := by
  simp only [nu,Mask173.reflect,Complex.norm_conj]

theorem budget (S : Finset G) (dense : 560684*N ≤ 5000001*#S) :
    (∑ i ∈ univ.erase (0:G), nu S i ^ 2) ≤ 7917681/1000000 := by
  have pos : 0 < #S := by have := NeZero.pos N; omega
  rw [mass S pos,sub_le_iff_le_add,div_le_iff₀ (by positivity)]
  have p : 560684*(N:ℝ) ≤ 5000001*(#S:ℝ) := by exact_mod_cast dense
  linarith only [p,show (0:ℝ) < #S by positivity]

theorem tangent (S X : Finset G) (t : ℝ) :
    2*t*(∑ x ∈ X, nu S x) - (#X:ℝ)*t^2 ≤ ∑ x ∈ X, nu S x ^ 2 := by
  have h := sum_le_sum (s:=X) (fun x _ =>
    show 2*t*nu S x - t^2 ≤ nu S x ^ 2 by nlinarith only [sq_nonneg (nu S x - t)])
  simpa only [sum_sub_distrib,← mul_sum,sum_const,nsmul_eq_mul] using h

theorem big (S : Finset G) (high : 1388/1000 ≤ excess S) :
    682/1000*(#(active S):ℝ) + 1388/1000 ≤ ∑ x ∈ active S, nu S x := by
  rw [excess,sum_sub_distrib,sum_const,nsmul_eq_mul] at high
  linarith only [high]

theorem upper (S : Finset G) (dense : 560684*N ≤ 5000001*#S)
    (high : 1388/1000 ≤ excess S) : #(active S) ≤ 12 := by
  have h := (tangent S (active S) (79/100)).trans ((sum_le_sum_of_subset_of_nonneg
    (show active S ⊆ univ.erase (0:G) from filter_subset _ _) (fun i _ _ => sq_nonneg _)).trans
    (budget S dense))
  by_contra! gt
  have c : (13:ℝ) ≤ #(active S) := by exact_mod_cast (show 13 ≤ #(active S) by omega)
  linarith only [big S high,c,h]

def Closed (X : Finset G) : Prop := ∀ x ∈ X, -x ∈ X

theorem translated (S Y : Finset G) (pos : 0 < #S) (a : G) (cl : Closed Y) :
    (#Y:ℝ)*(nu S a - 1) + (∑ y ∈ Y, nu S y) ≤ ∑ y ∈ Y.image (a+·), nu S y := by
  have shift : (∑ y ∈ Y, nu S (a-y)) = ∑ y ∈ Y, nu S (a+y) := by
    refine sum_bij (fun y _ => -y) cl (fun _ _ _ _ e => neg_injective e) ?_ ?_
    · exact fun y hy => ⟨-y,cl y hy,neg_neg y⟩
    · intros;rw [sub_eq_add_neg]
  have h := sum_le_sum (s:=Y) (fun y _ => Off189.strip S pos a y)
  rw [sum_add_distrib,shift,← mul_sum,sum_sub_distrib,sum_add_distrib,sum_const,sum_const,
    nsmul_eq_mul,nsmul_eq_mul] at h
  rw [sum_image (fun _ _ _ _ e => add_left_cancel e)]
  linarith only [h]

theorem parity (rough : 10000 < N.minFac) (Y : Finset G) (cy : Closed Y)
    (zero : 0 ∉ Y) : ∃ k : ℕ, #Y = 2*k := by
  obtain ⟨m,l,P,_⟩ := Signal175.orderMask Y
  have symY (z : G) : -z ∈ Y ↔ z ∈ Y :=
    ⟨fun h => by simpa using cy _ h,cy z⟩
  let K := (range m).filter (fun i => l i ∈ Y)
  have e : (univ.erase (0:G)).filter (fun z => z ∈ Y) = Y := by
    ext z
    simp only [mem_filter,mem_erase,mem_univ,and_true]
    exact ⟨And.right,fun h => ⟨fun e => zero (e ▸ h),h⟩⟩
  have count : (∑ _z ∈ Y, (1:ℝ)) = 2*(∑ _i ∈ K, (1:ℝ)) := by
    conv_lhs => rw [← e, sum_filter]
    rw [pairSum (Arc175.unit (by omega)) l P _ (fun x => by simp only [symY])]
    simp only [K,sum_filter]
  simp only [sum_const,nsmul_eq_mul,mul_one] at count
  exact ⟨#K, by exact_mod_cast count⟩

theorem crossing (rough : 10000 < N.minFac) (S X Y : Finset G) (dense : 560684*N ≤ 5000001*#S)
    (high : 1388/1000 ≤ excess S) (enough : 8 ≤ #(active S))
    (part : X ∪ Y = active S) (apart : Disjoint X Y)
    (cx : Closed X) (cy : Closed Y) (nx : X.Nonempty) (sizes : #X ≤ #Y) :
    ∃ a ∈ X, ∃ b ∈ Y, a+b ∈ active S := by
  obtain ⟨a,ha,top⟩ := exists_max_image X (nu S) nx
  have hX : X ⊆ active S := part ▸ subset_union_left
  have ha' := ((mem S a).mp (hX ha)).2
  have le : (#X:ℝ) ≤ #Y := by exact_mod_cast sizes
  have sm := mul_nonneg (sub_nonneg.mpr le) (sub_nonneg.mpr ha'.le)
  have h := sum_le_sum (s:=X) (fun x hx => top x hx)
  rw [sum_const,nsmul_eq_mul] at h
  have b := big S high
  rw [← part,sum_union apart,card_union_of_disjoint apart,Nat.cast_add] at b
  have pos : 0 < #S := by have := NeZero.pos N; omega
  let Z := Y.image (a+·)
  have cZ : #Z = #Y := card_image_of_injective _ (fun _ _ => add_left_cancel)
  have gt : 364/1000*(#Y:ℝ) + 1388/1000 ≤ ∑ z ∈ Z, nu S z := by
    have q : (#Y:ℝ)*(nu S a - 1) + (∑ y ∈ Y, nu S y) ≤ ∑ z ∈ Z, nu S z :=
      translated S Y pos a cy
    linarith only [b,h,sm,q]
  by_contra! no
  have nz : Z ⊆ univ.erase (0:G) := by
    intro z hz
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hz
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    have u := eq_neg_of_add_eq_zero_right e
    exact disjoint_left.mp apart (cx a ha) (u ▸ hy)
  have dj : Disjoint (active S) Z := by
    refine disjoint_left.mpr ?_
    intro z h1 h2
    obtain ⟨y,hy,rfl⟩ := mem_image.mp h2
    exact no a ha y hy h1
  have large : 5 ≤ #Y := by
    have small := sum_le_sum (s:=Z) (fun z hz => show nu S z ≤ 682/1000 by
      by_contra! more
      exact disjoint_left.mp dj ((mem S z).mpr ⟨(mem_erase.mp (nz hz)).1,more⟩) hz)
    rw [sum_const,cZ,nsmul_eq_mul] at small
    by_contra! lt
    have lt' : (#Y:ℝ) ≤ 4 := by exact_mod_cast (show #Y ≤ 4 by omega)
    linarith only [gt,small,lt']
  have all : active S ∪ Z ⊆ univ.erase (0:G) := union_subset (filter_subset _ _) nz
  have total := (sum_le_sum_of_subset_of_nonneg all (fun i _ _ => sq_nonneg (nu S i))).trans
    (budget S dense)
  rw [sum_union dj] at total
  have t := tangent S Z (64/100)
  rw [cZ] at t
  have m : (8:ℝ) ≤ #(active S) := by exact_mod_cast enough
  have nozero : (0:G) ∉ Y := by
    have hY : Y ⊆ active S := part ▸ subset_union_right
    exact fun h => ((mem S 0).mp (hY h)).1 rfl
  obtain ⟨j,p⟩ := parity rough Y cy nozero
  have k : (6:ℝ) ≤ #Y := by exact_mod_cast (show 6 ≤ #Y by omega)
  linarith only [gt,t,total,m,k,big S high,tangent S (active S) (856/1000)]

theorem paired (rough : 10000 < N.minFac) (S : Finset G) :
    ∃ (j : ℕ) (l : ℕ → G), #(active S) = 2*j ∧
      (∀ i ∈ range j, l i ≠ 0) ∧
      (∀ i ∈ range j, ∀ k ∈ range j, l i = l k ∨ l i = -l k → i=k) ∧
      (∀ i ∈ range j, 682/1000 < nu S (l i)) ∧
      excess S = 2*(∑ i ∈ range j, (nu S (l i) - 682/1000)) := by
  obtain ⟨m,l,P,sorted⟩ := Signal175.orderMask S
  let K := (range m).filter (fun i => 682/1000 < nu S (l i))
  have initial : K = range (#K) := by
    refine eq_of_subset_of_card_le ?_ (by rw [card_range])
    intro i hi
    obtain ⟨im,high⟩ := mem_filter.mp hi
    have le : range (i+1) ⊆ K := by
      intro k hk
      have ki : k ≤ i := Nat.le_of_lt_succ (mem_range.mp hk)
      exact mem_filter.mpr ⟨mem_range.mpr (ki.trans_lt (mem_range.mp im)),
        high.trans_le (sorted k i ki (mem_range.mp im))⟩
    have count := card_le_card le
    rw [card_range] at count
    exact mem_range.mpr count
  have sub : range (#K) ⊆ range m := by rw [← initial]; exact filter_subset _ _
  have pair (f : G → ℝ) (even : ∀ x, f (-x) = f x) :
      ∑ x ∈ active S, f x = 2*(∑ i ∈ range (#K), f (l i)) := by
    have u := Arc175.unit (N:=N) (by omega)
    rw [active, sum_filter, pairSum u l P _ (fun x => by rw [sym,even]),← initial]
    simp only [K,sum_filter]
  have count := pair (fun _ => 1) (by simp)
  simp only [sum_const,nsmul_eq_mul,mul_one,card_range] at count
  exact ⟨#K,l,by exact_mod_cast count,fun i hi => P.nz i (sub hi),
    fun i hi k hk => P.unique i (sub hi) k (sub hk),
    fun i hi => (mem_filter.mp (show i ∈ K by rw [initial];exact hi)).2,
    pair (fun x => nu S x - 682/1000) (fun x => by rw [sym])⟩

theorem size (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) :
    #(active S) = 8 ∨ #(active S) = 10 ∨ #(active S) = 12 := by
  obtain ⟨j,l,c,nz,uniq,large,pair⟩ := paired rough S
  have top := upper S dense high
  by_contra no
  have low : j ≤ 3 := by omega
  have cost := Tight177.cost rough S dense small j l nz uniq
  have e : ∑ i ∈ range j, min (1-nu S (l i)) (318/1000) =
      ∑ i ∈ range j, (1-nu S (l i)) := by
    refine sum_congr rfl (fun i hi => min_eq_left ?_)
    linarith only [large i hi]
  rw [e,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at cost
  rw [pair,sum_sub_distrib,sum_const,nsmul_eq_mul,card_range] at high
  interval_cases j <;> norm_num [Tight177.s] at cost high <;> linarith only [cost,high]

def Connected (A : Finset G) : Prop :=
  ∀ X Y : Finset G, X ∪ Y = A → Disjoint X Y → Closed X → Closed Y →
    X.Nonempty → Y.Nonempty → ∃ a ∈ X, ∃ b ∈ Y, a+b ∈ A

theorem connected (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) : Connected (active S) := by
  have enough : 8 ≤ #(active S) := by have := size rough S dense small high; omega
  intro X Y part apart cx cy nx ny
  rcases le_total (#X) (#Y) with h|h
  · exact crossing rough S X Y dense high enough part apart cx cy nx h
  obtain ⟨b,hb,a,ha,e⟩ := crossing rough S Y X dense high enough ((union_comm _ _).trans part)
    apart.symm cy cx ny h
  exact ⟨a,ha,b,hb,by rwa [add_comm]⟩


def extend (X : Finset G) (b : G) : Finset G := insert b (insert (-b) X)

inductive Built : Finset G → ℕ → Prop
| seed (a : G) : Built (extend ∅ a) 1
| derive {X k} (h : Built X k) (a b : G) (ha : a ∈ X) (nb : b ∉ X)
    (rule : a+b ∈ X ∨ a+b = -b) : Built (extend X b) k
| branch {X k} (h : Built X k) (a b : G) (ha : a ∈ X) (nb : b ∉ X)
    (new : a+b ∉ extend X b) : Built (extend (extend X b) (a+b)) (k+1)

omit [NeZero N] in
theorem grow (A X : Finset G) (u : IsUnit (2:G)) (zero : 0 ∉ A)
    (cl : Closed A) (sub : X ⊆ A) (cx : Closed X) (b : G) (hb : b ∈ A) (out : b ∉ X) :
    extend X b ⊆ A ∧ Closed (extend X b) ∧ #(extend X b) = #X + 2 := by
  have ne : b ≠ -b := by
    intro e
    have z : b = 0 := u.mul_right_inj.mp (by rw [two_mul,mul_zero];exact eq_neg_iff_add_eq_zero.mp e)
    exact zero (z ▸ hb)
  have no : -b ∉ X := by intro h; exact out (by simpa using cx _ h)
  refine ⟨insert_subset hb (insert_subset (cl _ hb) sub),?_,?_⟩
  · intro z hz
    simp only [extend,mem_insert] at hz ⊢
    rcases hz with rfl|rfl|h
    · exact .inr (.inl rfl)
    · exact .inl (neg_neg _)
    · exact .inr (.inr (cx _ h))
  · simp [extend,card_insert_of_notMem,ne,out,no]

omit [NeZero N] in
theorem build (A : Finset G) (u : IsUnit (2:G)) (zero : 0 ∉ A)
    (cl : Closed A) (conn : Connected A) (non : A.Nonempty) :
    ∃ k, Built A k ∧ 4*k ≤ #A + 2 := by
  classical
  let Good := fun X : Finset G => X.Nonempty ∧ Closed X ∧ ∃ k, Built X k ∧ 4*k ≤ #X + 2
  let L := A.powerset.filter Good
  have start : L.Nonempty := by
    obtain ⟨a,ha⟩ := non
    obtain ⟨sub,cx,n⟩ := grow A ∅ u zero cl (empty_subset _) (by simp [Closed]) a ha (by simp)
    exact ⟨extend ∅ a,mem_filter.mpr ⟨mem_powerset.mpr sub,⟨_,mem_insert_self _ _⟩,cx,
      1,.seed a,by rw [n,card_empty]⟩⟩
  obtain ⟨X,hX,top⟩ := exists_max_image L card start
  obtain ⟨small,nx,cx,k,hk,bound⟩ := mem_filter.mp hX
  have sub := mem_powerset.mp small
  by_cases eq : X = A
  · subst X;exact ⟨k,hk,bound⟩
  let Y := A \ X
  have ny : Y.Nonempty := sdiff_nonempty.mpr (fun h => eq (Subset.antisymm sub h))
  have cy : Closed Y := by
    intro z hz
    obtain ⟨ha,hx⟩ := mem_sdiff.mp hz
    exact mem_sdiff.mpr ⟨cl _ ha,fun h => hx (by simpa using cx _ h)⟩
  obtain ⟨a,ha,b,hb,ab⟩ := conn X Y (union_sdiff_of_subset sub) disjoint_sdiff_self_right cx cy nx ny
  obtain ⟨inside,out⟩ := mem_sdiff.mp hb
  obtain ⟨sub1,c1,n1⟩ := grow A X u zero cl sub cx b inside out
  exfalso
  by_cases old : a+b ∈ extend X b
  · have rule : a+b ∈ X ∨ a+b = -b := by
      simp only [extend,mem_insert] at old
      rcases old with h|h|h
      · exact (zero ((add_eq_right.mp h) ▸ sub ha)).elim
      · exact Or.inr h
      · exact Or.inl h
    have max1 := top (extend X b) (mem_filter.mpr ⟨mem_powerset.mpr sub1,⟨_,mem_insert_self _ _⟩,c1,
      k,.derive hk a b ha out rule,by omega⟩)
    omega
  obtain ⟨sub2,c2,n2⟩ := grow A _ u zero cl sub1 c1 (a+b) ab old
  have max2 := top (extend (extend X b) (a+b)) (mem_filter.mpr ⟨mem_powerset.mpr sub2,
    ⟨_,mem_insert_self _ _⟩,c2,k+1,.branch hk a b ha out old,by omega⟩)
  omega

theorem three (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (small : 2*#S ≤ N)
    (high : 1388/1000 ≤ excess S) :
    ∃ k ≤ 3, Built (active S) k ∧ 4*k ≤ #(active S) + 2 := by
  have sizeA := size rough S dense small high
  have nz : (0:G) ∉ active S := by simp [mem]
  have cl : Closed (active S) := by
    intro x hx
    rw [mem,sym,neg_ne_zero]
    exact (mem S x).mp hx
  have n : (active S).Nonempty := card_pos.mp (by omega)
  obtain ⟨k,h,b⟩ := build _ (Arc175.unit (by omega)) nz cl (connected rough S dense small high) n
  exact ⟨k,by omega,h,b⟩

#print axioms build
#print axioms three
#print axioms budget
#print axioms upper
#print axioms translated
#print axioms crossing
#print axioms parity
#print axioms paired
#print axioms size
#print axioms connected
end
end Queens.Connect192
