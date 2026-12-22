import Queens.Bounds.Shift169.Strict
import Queens.Bounds.Fourier171.Improved

namespace Queens.Board171
open Finset Audit168 Links168 Endpoint168 Fourier171.Improved
open scoped Classical
noncomputable section

/-- Enlarge every family to exactly N-k retained labels. The additional entries
are still zero. All twelve losses will use this one choice. -/
theorem shared {n k h : ℕ} {R : Keep} (bal : Balanced n k h R) :
    ∃ T : Keep, (∀ i, R i ⊆ T i) ∧ (∀ i, T i ⊆ axis (n+h)) ∧
      ∀ i, #(axis (n+h) \ T i) = k := by
  choose D sub count using fun i => exists_subset_card_eq (deleted bal i).1
  refine ⟨fun i => axis (n+h) \ D i, ?_, fun _ => sdiff_subset, ?_⟩
  · intro i z hz
    exact mem_sdiff.mpr ⟨bal.sub i hz,fun e => (mem_sdiff.mp (sub i e)).2 hz⟩
  intro i
  have eq : axis (n+h) \ (axis (n+h) \ D i) = D i := by
    ext z
    simp only [mem_sdiff]
    have a : z ∈ D i → z ∈ axis (n+h) := fun e => (mem_sdiff.mp (sub i e)).1
    tauto
  rw [eq, count]

theorem compare {R T : Keep} (sub : ∀ i, R i ⊆ T i) (N : ℕ) (y : Vec) :
    charges N T y ≤ charges N R y := by
  have l (a b c : Torus21.Kind) : loss N T y a b c ≤ loss N R y a b c := by
    apply sum_le_sum
    intro p _
    unfold edge
    by_cases h : atLine N c p ∈ R c
    · rw [ite_eq_left h, ite_eq_left (sub c h)]
    · rw [ite_eq_right h]
      split
      · exact sq_nonneg _
      · exact le_rfl
  unfold charges
  repeat' first | apply add_le_add | apply l

/-- Open estimate involving only a cyclic group with four masks, independent
of physical board realizability. No coherence assumption on the clues. -/
def MaskBound (b : ℝ) : Prop :=
  ∀ N k : ℕ, 1000 < N.minFac → Odd (N:ℤ) → 1111*N ≤ 10000*k → 8*k ≤ N →
    ∀ T : Keep, (∀ i, T i ⊆ axis N) → (∀ i, #(axis N \ T i) = k) →
      ∀ y : Vec, ZeroOut T y → b*k*mass4 N y ≤ charges N T y

def MaskEstimate := MaskBound beta

/-- Unconditional control at exactly the same interface, with a smaller constant. -/
theorem elementary : MaskBound (6 * 5434 / 3430000) := by
  intro N k rough odd dense _ T _ card y zero
  have : NeZero N := by
    constructor
    intro e
    subst N
    simp at rough
  obtain ⟨P,m,e⟩ := bundle (k:=k) odd (fun i => (card i).ge) y zero
  have s := sum_le_sum (s := univ) (fun i _ => Shift169.charge (P i) dense rough)
  rw [← mul_sum, ← mul_sum, m] at s
  linarith only [s,e]

theorem coercive (estimate : MaskEstimate) {n k h : ℕ} {R : Keep}
    (odd : Odd ((n:ℤ)+h)) (bal : Balanced n k h R)
    (rough : 1000 < (n+h).minFac) (rate : 10000000*k ≤ 1120151*n)
    (pad : 5000000*h ≤ n) : Inverse168.Margin n h R := by
  apply Inverse168.margin_of_links bal
  intro y zero
  have nn (a : Torus21.Kind) : 0 ≤ norm2 (n+h) y a := sum_nonneg fun _ _ => sq_nonneg _
  have m : 0 ≤ mass4 (n+h) y :=
    add_nonneg (add_nonneg (add_nonneg (nn _) (nn _)) (nn _)) (nn _)
  have pay := payment odd bal y zero
  rw [Nat.cast_add] at pay
  apply Fourier171.Improved.margin rate pad _ _ m
  · have pos (a b c : Torus21.Kind) : 0 ≤ loss (n+h) R y a b c := by
      apply sum_nonneg
      intro p _
      unfold edge
      split <;> positivity
    have q : 0 ≤ charges (n+h) R y := by
      unfold charges
      repeat' first | apply add_nonneg | apply pos
    linarith only [pay,q]
  · intro dense
    obtain ⟨T,sub,inside,card⟩ := shared bal
    have o : Odd ((n+h:ℕ):ℤ) := by simpa using odd
    have z : ZeroOut T y := fun i u a => zero i u (fun e => a (sub i e))
    have q := (estimate _ _ rough o dense (by omega) T inside card y z).trans
      (compare sub (n+h) y)
    linarith only [pay,q]

theorem above_plan (estimate : MaskEstimate) : Audit159.Fractional (1120151/10000000) := by
  obtain ⟨L,par⟩ := Shift169.padding
  refine ⟨1/20000000,5000002,L,by norm_num,by norm_num,?_⟩
  intro b hn hr
  obtain ⟨hn0,h,lo,hi,rough,odd⟩ := par b.n hn
  have rate : 10000000*b.pins.length ≤ 1120151*b.n := by
    exact_mod_cast (show 10000000*(b.pins.length:ℝ) ≤ 1120151*b.n by linarith)
  obtain ⟨R,bal,allowed,axes⟩ := retain (valid b) h
  have hm : 0 < b.m := by unfold Audit159.Input.m; omega
  have slack : (1/20000000 : ℝ) * ((b.n:ℝ)-b.pins.length+h) ≤ h := by
    have l : (b.n:ℝ) ≤ 10000000*h := by exact_mod_cast lo
    linarith [Nat.cast_nonneg (α:=ℝ) b.pins.length, Nat.cast_nonneg (α:=ℝ) h]
  have gap := coercive estimate odd bal rough rate hi
  obtain ⟨y,eq,price⟩ := Inverse168.response odd bal (by omega) (by omega) gap
  exact Real168.plan (b:=b) bal allowed axes hm _ slack y eq price

/-- 11.20151% of the side conditional on MaskEstimate, including equality, for sufficiently large ordinary boards. -/
theorem ordinary (estimate : MaskEstimate) :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C →
      10000000 * C.length ≤ 1120151 * n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c := by
  obtain ⟨N,h⟩ := Audit159.ordinary _ (by norm_num) (above_plan estimate)
  refine ⟨N,?_⟩
  intro n C ok rate hn
  have hr : 10000000 * (C.length:ℝ) ≤ 1120151 * n := by exact_mod_cast rate
  exact h n C ok (by linarith) hn

#print axioms shared
#print axioms compare
#print axioms elementary
#print axioms coercive
#print axioms above_plan
#print axioms ordinary
end
end Queens.Board171
