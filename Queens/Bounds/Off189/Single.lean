import Queens.Bounds.Reduce186.Ray

namespace Queens.Off189
open Finset Mask173 ZMod Reduce186
open scoped ComplexConjugate
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

-- A strengthened version of Gram181.features, retaining the upper bound 1.
theorem features (S : Finset G) :
    ∃ p : G → G → ℝ, (∀ a i, p a i ≤ 1) ∧ (∀ a, ∑ i ∈ S, p a i = ‖coeff (mask S) a‖) ∧
    ∀ a b, 2*(∑ i ∈ S, p a i * p b i) ≤
      ‖coeff (mask S) (a+b)‖ + ‖coeff (mask S) (a-b)‖ := by
  let F := coeff (mask S)
  choose u hu eu using fun a => Complex.exists_norm_eq_mul_self (F a)
  let c := fun k i : G => stdAddChar (-(i*k))
  have cs (k : G) : ∑ i ∈ S, c k i = F k := (Poll174.mask_sum S k).symm
  refine ⟨fun a i => (u a*c a i).re, ?_, ?_, ?_⟩
  · intro a i
    exact (Complex.re_le_norm _).trans_eq (by simp [hu,c])
  · intro a
    rw [← Complex.re_sum,← mul_sum,cs,← eu,Complex.ofReal_re]
  intro a b
  have aux (t : ℂ) (ht : ‖t‖ = 1) (k : G) :
      ∑ i ∈ S, (t*c k i).re ≤ ‖F k‖ := by
    rw [← Complex.re_sum,← mul_sum,cs]
    exact (Complex.re_le_norm _).trans_eq (by rw [norm_mul,ht,one_mul])
  have ident (i : G) : 2*((u a*c a i).re*(u b*c b i).re) =
      (u a*u b*c (a+b) i).re+(u a*conj (u b)*c (a-b) i).re := by
    have dif : c (a-b) i = c a i * conj (c b i) := by
      simp only [c,sub_eq_add_neg,mul_add,mul_neg,neg_add,AddChar.map_add_eq_mul,
        ← AddChar.map_neg_eq_conj]
    have add : c (a+b) i = c a i * c b i := by
      simp only [c,mul_add,neg_add,AddChar.map_add_eq_mul]
    rw [dif,add,mul_mul_mul_comm (u a) (u b),mul_mul_mul_comm (u a) (conj (u b)),← map_mul]
    simp only [Complex.mul_re,Complex.mul_im,Complex.conj_re,Complex.conj_im]
    ring
  rw [mul_sum]
  simp_rw [ident]
  rw [sum_add_distrib]
  exact add_le_add (aux _ (by rw [norm_mul,hu,hu,one_mul]) (a+b))
    (aux _ (by rw [norm_mul,Complex.norm_conj,hu,hu,one_mul]) (a-b))


theorem strip (S : Finset G) (pos : 0 < #S) (a b : G) :
    2*(nu S a + nu S b - 1) ≤ nu S (a+b) + nu S (a-b) := by
  obtain ⟨p,bound,hp,corr⟩ := features S
  have h := sum_le_sum (s:=S) (fun i _ =>
    show p a i + p b i - 1 ≤ p a i * p b i by
      nlinarith only [mul_nonneg (sub_nonneg.mpr (bound a i)) (sub_nonneg.mpr (bound b i))])
  rw [sum_sub_distrib,sum_add_distrib,hp,hp,sum_const,nsmul_eq_mul,mul_one] at h
  have np : 0 < (#S:ℝ) := by exact_mod_cast pos
  unfold nu
  field_simp
  linarith only [corr a b,h]

def lab : ℕ → ℤ × ℤ
  | 0 => (1,0)
  | 1 => (2,0)
  | 2 => (3,0)
  | 3 => (4,0)
  | 4 => (0,1)
  | 5 => (1,1)
  | 6 => (1,-1)
  | 7 => (2,1)
  | 8 => (2,-1)
  | 9 => (3,1)
  | 10 => (3,-1)
  | _ => (5,0)

set_option maxHeartbeats 4000000 in
theorem checkLab : ∀ i : Fin 12, lab i ≠ 0 ∧ (lab i).1.natAbs ≤ 5 ∧ (lab i).2.natAbs ≤ 1 ∧
    ∀ j : Fin 12, lab i = lab j ∨ lab i = -lab j → i=j := by decide +kernel

def val (a b : G) (v : ℤ × ℤ) : G := (v.1:G)*a + (v.2:G)*b

omit [NeZero N] in
theorem sep (a b : G)
    (free : ∀ v : ℤ × ℤ, v ≠ 0 → v.1.natAbs ≤ 10 → v.2.natAbs ≤ 2 → val a b v ≠ 0) :
    (∀ i ∈ range 12, val a b (lab i) ≠ 0) ∧
    ∀ i ∈ range 12, ∀ j ∈ range 12, val a b (lab i) = val a b (lab j) ∨
      val a b (lab i) = -val a b (lab j) → i=j := by
  constructor
  · intro i hi
    have h := checkLab ⟨i,mem_range.mp hi⟩
    exact free _ h.1 (h.2.1.trans (by decide)) (h.2.2.1.trans (by decide))
  intro i hi j hj e
  have p := checkLab ⟨i,mem_range.mp hi⟩
  have q := checkLab ⟨j,mem_range.mp hj⟩
  have same (h : lab i = lab j ∨ lab i = -lab j) : i=j :=
    congrArg Fin.val (p.2.2.2 ⟨j,mem_range.mp hj⟩ h)
  have p1 : (lab i).1.natAbs ≤ 5 := p.2.1
  have p2 : (lab i).2.natAbs ≤ 1 := p.2.2.1
  have q1 : (lab j).1.natAbs ≤ 5 := q.2.1
  have q2 : (lab j).2.natAbs ≤ 1 := q.2.2.1
  by_contra ne
  rcases e with e|e
  · apply free (lab i - lab j) (fun h => ne (same (.inl (sub_eq_zero.mp h))))
      (by simp only [Prod.fst_sub]; omega) (by simp only [Prod.snd_sub]; omega)
    rw [show val a b (lab i - lab j) = val a b (lab i) - val a b (lab j) by
      simp [val]; ring,e,sub_self]
  · apply free (lab i + lab j) (fun h => ne (same (.inr (eq_neg_of_add_eq_zero_left h))))
      (by simp only [Prod.fst_add]; omega) (by simp only [Prod.snd_add]; omega)
    rw [show val a b (lab i + lab j) = val a b (lab i) + val a b (lab j) by
      simp [val]; ring,e,neg_add_cancel]

theorem harmonics (S : Finset G) (pos : 0 < #S) (a : G) (ha : 956/1000 ≤ nu S a) :
    824/1000 ≤ nu S (2*a) ∧ 604/1000 ≤ nu S (3*a) ∧ 296/1000 ≤ nu S (4*a) := by
  have g2 := Signal175.signal S pos a a (1/2) (1/2) (by norm_num) (by norm_num)
  have g3 := Signal175.signal S pos a (2*a) (2/3) (1/3) (by norm_num) (by norm_num)
  have g4 := Signal175.signal S pos (2*a) (2*a) (1/2) (1/2) (by norm_num) (by norm_num)
  rw [← two_mul a] at g2
  rw [show a+2*a = 3*a by ring] at g3
  rw [show 2*a+2*a = 4*a by ring] at g4
  exact ⟨by linarith,by linarith,by linarith⟩

def tangent : ℕ → ℝ
  | 0 => 956/1000
  | 1 => 824/1000
  | 2 => 604/1000
  | 3 => 296/1000
  | 4 => 682/1000
  | 5 | 6 => 638/1000
  | 7 | 8 => 506/1000
  | 9 | 10 => 286/1000
  | _ => 0

set_option maxHeartbeats 4000000 in
theorem narrow (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (a b : G) (large : 682/1000 ≤ nu S b)
    (free : ∀ v : ℤ × ℤ, v ≠ 0 → v.1.natAbs ≤ 10 → v.2.natAbs ≤ 2 → val a b v ≠ 0) :
    nu S a < 956/1000 := by
  by_contra! high
  have pos : 0 < #S := by have := NeZero.pos N; omega
  obtain ⟨nz,uniq⟩ := sep a b free
  let r := fun i => val a b (lab i)
  have mass := Short183.Triple.selected rough S dense r nz uniq
  have ts : ∑ i ∈ range 12, (nu S (r i) - tangent i)^2 ≥ 0 :=
    sum_nonneg (fun i _ => sq_nonneg _)
  obtain ⟨h2,h3,h4⟩ := harmonics S pos a high
  have c1 := strip S pos a b
  have c2 := strip S pos (2*a) b
  have c3 := strip S pos (3*a) b
  norm_num [r,val,lab,tangent,sum_range_succ,sub_eq_add_neg] at mass ts
  simp only [sub_eq_add_neg] at c1 c2 c3
  linarith only [high,large,mass,ts,h2,h3,h4,c1,c2,c3]

omit [NeZero N] in
theorem freeOfRay (rough : 10000 < N.minFac) (a b : G) (na : a ≠ 0) (nb : b ≠ 0)
    (off : ¬Ray a b) (i j : ℤ) (small : i.natAbs ≤ 20) (tiny : j.natAbs ≤ 2)
    (ne : i ≠ 0 ∨ j ≠ 0) : (i:G)*a + (j:G)*b ≠ 0 := by
  intro e
  by_cases hi : i = 0
  · subst i
    have u := coeff_unit rough j (by omega) (by omega)
    exact nb (u.mul_right_inj.mp (by simpa using e : (j:G)*b = (j:G)*0))
  by_cases hj : j = 0
  · subst j
    have u := coeff_unit rough i hi (by omega)
    exact na (u.mul_right_inj.mp (by simpa using e : (i:G)*a = (i:G)*0))
  exact off ⟨-i,j,by omega,hj,by omega,by rw [Int.cast_neg,neg_mul]; exact eq_neg_of_add_eq_zero_right e⟩

theorem single (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (a b : G) (na : a ≠ 0) (nb : b ≠ 0)
    (large : 682/1000 ≤ nu S b) (off : ¬Ray a b) :
    nu S a < 956/1000 ∧ nu S (2*a) < 956/1000 := by
  have f := freeOfRay rough a b na nb off
  constructor
  · apply narrow rough S dense a b large
    rintro ⟨i,j⟩ ne h k
    have ne2 : i ≠ 0 ∨ j ≠ 0 := by by_contra! h; exact ne (by rw [h.1,h.2]; rfl)
    exact f i j (h.trans (by decide)) k ne2
  · apply narrow rough S dense (2*a) b large
    rintro ⟨i,j⟩ ne h k
    change i.natAbs ≤ 10 at h
    have ne2 : i ≠ 0 ∨ j ≠ 0 := by by_contra! h; exact ne (by rw [h.1,h.2]; rfl)
    have p := f (2*i) j (by omega) k (by omega)
    change (i:G)*(2*a)+(j:G)*b ≠ 0
    simp only [Int.cast_mul,Int.cast_ofNat] at p
    rw [show (i:G)*(2*a) = 2*i*a by ring]
    exact p

def Pair (S : Finset G) : Prop :=
  ∀ a b : G, a ≠ 0 → b ≠ 0 → 682/1000 < nu S b → ¬Ray a b →
    nu S a + nu S (2*a) ≤ 16290/10000

theorem force (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (input : Pair S)
    (a b : G) (na : a ≠ 0) (nb : b ≠ 0) (large : 682/1000 < nu S b)
    (cheap : cost S a < 3616/10000) : Ray a b := by
  by_contra off
  obtain ⟨p,q⟩ := single rough S dense a b na nb large.le off
  have t := input a b na nb large off
  unfold cost Chain178.c at cheap
  rw [min_def,min_def] at cheap
  split at cheap <;> split at cheap <;> linarith
set_option exponentiation.threshold 7000 in
/-- All active supports on X admitting an edge with saving above .2744
starting in Y. Only the pair upper bound remains an explicit input. -/
theorem linear (rough : 10000 < N.minFac) (X Y : Finset G) (nx : 0 ∉ X) (ny : 0 ∉ Y) :
    ∃ F : Finset (Finset G), #F ≤ #Y * 2^(81*81 : ℕ) ∧
      ∀ S : Finset G, 560684*N ≤ 5000001*#S → Pair S → (∃ a ∈ Y, cost S a < 3616/10000) →
        X.filter (fun b => 682/1000 < nu S b) ∈ F := by
  classical
  let C := fun a => X.filter (Ray a)
  refine ⟨Y.biUnion (fun a => (C a).powerset),?_,?_⟩
  · calc
      _ ≤ ∑ a ∈ Y, #((C a).powerset) := card_biUnion_le
      _ ≤ ∑ _a ∈ Y, 2^(81*81 : ℕ) := by
        refine sum_le_sum (fun a _ => ?_)
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (ray_count rough (C a) a (fun _ h => (mem_filter.mp h).2))
      _ = _ := by rw [sum_const,smul_eq_mul]
  rintro S dense test ⟨a,ma,cheap⟩
  have na : a ≠ 0 := by intro e;subst a;exact ny ma
  refine mem_biUnion.mpr ⟨a,ma,mem_powerset.mpr ?_⟩
  intro b hb
  obtain ⟨mb,high⟩ := mem_filter.mp hb
  have nb : b ≠ 0 := by intro e;subst b;exact nx mb
  exact mem_filter.mpr ⟨mb,force rough S dense test a b na nb high cheap⟩


def D : Finset ℤ := (Icc (-20:ℤ) 20).filter (fun t => t ≠ 0 ∧ (t.natAbs ≤ 10 ∨ t=2*(t/2)))
set_option maxHeartbeats 2000000 in
theorem count : #D = 30 := by decide +kernel

theorem constrain (rough : 10000 < N.minFac) (S : Finset G)
    (dense : 560684*N ≤ 5000001*#S) (a b : G) (na : a ≠ 0) (nb : b ≠ 0)
    (high : 956/1000 ≤ nu S a) (large : 682/1000 ≤ nu S b) :
    ∃ t ∈ D, (t:G)*a = 2*b := by
  have fail : ¬∀ v : ℤ × ℤ, v ≠ 0 → v.1.natAbs ≤ 10 → v.2.natAbs ≤ 2 → val a b v ≠ 0 :=
    fun h => high.not_gt (narrow rough S dense a b large h)
  push Not at fail
  obtain ⟨⟨i,j⟩,ne,h,k,e⟩ := fail
  change i.natAbs ≤ 10 at h
  change j.natAbs ≤ 2 at k
  change (i:G)*a + (j:G)*b = 0 at e
  have ni : i ≠ 0 := by
    intro z
    subst i
    have u := coeff_unit rough j (by intro h; exact ne (by rw [h];rfl)) (by omega)
    exact nb (u.mul_right_inj.mp (by simpa using e : (j:G)*b = (j:G)*0))
  have nj : j ≠ 0 := by
    intro z
    subst j
    have u := coeff_unit rough i ni (by omega)
    exact na (u.mul_right_inj.mp (by simpa using e : (i:G)*a = (i:G)*0))
  have cases : j = -2 ∨ j = -1 ∨ j = 1 ∨ j = 2 := by omega
  rcases cases with rfl|rfl|rfl|rfl
  · refine ⟨i,by simp only [D,mem_filter,mem_Icc];omega,?_⟩
    push_cast at e
    linear_combination e
  · refine ⟨2*i,by simp only [D,mem_filter,mem_Icc];omega,?_⟩
    push_cast at e ⊢
    linear_combination 2*e
  · refine ⟨-2*i,by simp only [D,mem_filter,mem_Icc];omega,?_⟩
    push_cast at e ⊢
    linear_combination -2*e
  · refine ⟨-i,by simp only [D,mem_filter,mem_Icc];omega,?_⟩
    push_cast at e ⊢
    linear_combination -e

theorem highLinear (rough : 10000 < N.minFac) (X Y : Finset G) (nx : 0 ∉ X) (ny : 0 ∉ Y) :
    ∃ F : Finset (Finset G), #F ≤ #Y * 2^30 ∧
      ∀ S : Finset G, 560684*N ≤ 5000001*#S → (∃ a ∈ Y, 956/1000 ≤ nu S a) →
        X.filter (fun b => 682/1000 < nu S b) ∈ F := by
  classical
  let C := fun a => X.filter (fun b => ∃ t ∈ D, (t:G)*a = 2*b)
  have bound (a : G) : #(C a) ≤ 30 := by
    have cov : ∀ b ∈ C a, ∃ t ∈ D, (t:G)*a = 2*b := fun b h => (mem_filter.mp h).2
    choose! t mt eq using cov
    rw [← count]
    apply card_le_card_of_injOn t mt
    intro b hb c hc same
    have u : IsUnit (2:G) := by simpa using coeff_unit rough (2:ℤ) (by decide) (by decide)
    exact u.mul_right_inj.mp ((eq b hb).symm.trans (by rw [same,eq c hc]))
  refine ⟨Y.biUnion (fun a => (C a).powerset),?_,?_⟩
  · calc
      _ ≤ ∑ a ∈ Y, #((C a).powerset) := card_biUnion_le
      _ ≤ ∑ _a ∈ Y, 2^30 := by
        refine sum_le_sum (fun a _ => ?_)
        rw [card_powerset]
        exact Nat.pow_le_pow_right (by decide) (bound a)
      _ = _ := by rw [sum_const,smul_eq_mul]
  rintro S dense ⟨a,ma,high⟩
  have na : a ≠ 0 := by intro e;subst a;exact ny ma
  refine mem_biUnion.mpr ⟨a,ma,mem_powerset.mpr ?_⟩
  intro b hb
  obtain ⟨mb,large⟩ := mem_filter.mp hb
  have nb : b ≠ 0 := by intro e;subst b;exact nx mb
  exact mem_filter.mpr ⟨mb,constrain rough S dense a b na nb high large.le⟩

#print axioms constrain
#print axioms highLinear
#print axioms strip
#print axioms harmonics
#print axioms narrow
#print axioms single
#print axioms force
#print axioms linear
end
end Queens.Off189
