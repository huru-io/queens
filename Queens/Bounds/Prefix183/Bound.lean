import Queens.Bounds.Poll174.Clipped

namespace Queens.Prefix183
open Finset Poll174
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Concentration of the representation mass on an arbitrary set of labels. -/
theorem prefix_count (A B T : Finset G) (same : B.card = A.card)
    (small : 2*A.card ≤ N) (early : T.card ≤ 2*A.card) :
    4*(∑ x ∈ T, rep A B x) + (2*A.card-T.card)^2 ≤
      4*A.card^2 + 1 + (N / N.minFac)^2 := by
  let t := (2*A.card-T.card)/2
  have rounded : 2*t+T.card = 2*A.card ∨ 2*t+T.card+1 = 2*A.card := by
    unfold t
    omega
  have paid : 4*t*(A.card+B.card) ≤ 4*clip A B t + 4*t*t + (N / N.minFac)^2 := by
    by_cases h : 0 < t
    · exact clipped A B t h (by omega) (by omega) (by omega)
    · rw [show t=0 by omega]
      simp
  have account : (∑ x ∈ T, rep A B x) + clip A B t ≤ T.card*t + A.card * B.card := by
    have u := sum_le_sum (s:=T) (f:=rep A B)
      (g:=fun x => t + (rep A B x - min t (rep A B x))) (fun x _ => by omega)
    rw [sum_add_distrib,sum_const,smul_eq_mul] at u
    have v : (∑ x ∈ T, (rep A B x - min t (rep A B x))) ≤
        ∑ x, (rep A B x - min t (rep A B x)) :=
      sum_le_sum_of_subset_of_nonneg (subset_univ T) (fun _ _ _ => Nat.zero_le _)
    have w : (∑ x, (rep A B x - min t (rep A B x))) + clip A B t = A.card*B.card := by
      rw [clip,← sum_add_distrib,← total]
      exact sum_congr rfl fun _ _ => Nat.sub_add_cancel (min_le_right _ _)
    omega
  rw [same] at paid account
  zify [early] at paid account rounded ⊢
  rcases rounded with h|h
  · nlinarith only [account,paid,congrArg (fun v : ℤ => (v-2*(A.card:ℤ))^2) h]
  · have e : (2*(t:ℤ)+T.card - 2*A.card)^2 = 1 := by
      rw [show 2*(t:ℤ)+T.card - 2*A.card = -1 by omega]
      norm_num
    nlinarith only [account,paid,e]

#print axioms prefix_count
end Queens.Prefix183

namespace Queens.Prefix183
open Finset Poll174
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

theorem prefix_real (A B T : Finset G) (same : B.card = A.card) (small : 2*A.card ≤ N) :
    4*(∑ x ∈ T, (rep A B x : ℝ)) + (max 0 (2*(A.card:ℝ)-T.card))^2 ≤
      4*(A.card:ℝ)^2 + 1 + ((N / N.minFac : ℕ):ℝ)^2 := by
  rcases le_total T.card (2*A.card) with early|late
  · have h := prefix_count A B T same small early
    rw [max_eq_right (sub_nonneg.mpr (by exact_mod_cast early))]
    have t := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast [early] at t
    exact t
  · have h := (sum_le_sum_of_subset_of_nonneg (f:=rep A B) (subset_univ T)
      (fun _ _ _ => Nat.zero_le _)).trans_eq (total A B)
    rw [same] at h
    rw [max_eq_left (sub_nonpos.mpr (by exact_mod_cast late))]
    have t := Nat.cast_le (α:=ℝ) |>.mpr h
    push_cast at t
    nlinarith only [t,sq_nonneg ((N / N.minFac : ℕ):ℝ)]

theorem normalize {ρ D n k m z h : ℝ} (positive : 0 < ρ) (dp : 0 < D)
    (np : 0 < n) (mp : 0 ≤ m) (density : ρ*n ≤ k) (hp : 0 ≤ h)
    (hn : D*h ≤ n) (dn : D ≤ n)
    (control : 4*z + (max 0 (2*k-m))^2 ≤ 4*k^2 + 1 + h^2) :
    z / k^2 ≤ 1 - (max 0 (1 - (m/n)/(2*ρ)))^2 + 1/(2*(D*ρ)^2) := by
  have kp : 0 < k := lt_of_lt_of_le (by positivity) density
  have hr : h ≤ k/(D*ρ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left hn positive.le,density]
  have dr : 1 ≤ k/(D*ρ) := by
    apply (le_div_iff₀ (by positivity)).mpr
    linarith only [mul_le_mul_of_nonneg_left dn positive.le,density]
  have edge : 2*k*max 0 (1 - (m/n)/(2*ρ)) ≤ max 0 (2*k-m) := by
    rw [mul_max_of_nonneg _ _ (by positivity : 0 ≤ 2*k),mul_zero]
    refine max_le_max le_rfl ?_
    have lower : m ≤ 2*k*((m/n)/(2*ρ)) := by
      field_simp
      nlinarith only [mul_le_mul_of_nonneg_left density mp]
    linarith only [lower]
  apply (div_le_iff₀ (by positivity)).mpr
  rw [add_mul,show 1/(2*(D*ρ)^2)*k^2 = (k/(D*ρ))^2/2 by field_simp]
  nlinarith only [control,pow_le_pow_left₀ (by positivity) edge 2,
    pow_le_pow_left₀ hp hr 2,pow_le_pow_left₀ (by norm_num) dr 2]

#print axioms normalize
end Queens.Prefix183

namespace Queens.Prefix183
open Finset Poll174
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Count ordered pairs of marks of S with difference x. -/
def differences (S : Finset G) (x : G) : ℕ :=
  ∑ a ∈ S, ∑ b ∈ S, if a-b=x then 1 else 0

omit [NeZero N] in
theorem difference_rep (S : Finset G) (x : G) :
    differences S x = rep S (S.image Neg.neg) x := by
  unfold differences rep
  apply sum_congr rfl
  intro a _
  have e (b : G) : a-b=x ↔ b=a-x := by
    rw [sub_eq_iff_eq_add,eq_sub_iff_add_eq,add_comm x,eq_comm]
  have f : x-a ∈ S.image Neg.neg ↔ a-x ∈ S := by
    rw [← neg_sub]
    constructor
    · intro h
      obtain ⟨y,hy,eq⟩ := mem_image.mp h
      exact (neg_injective eq) ▸ hy
    · intro h
      exact mem_image_of_mem _ h
  simp_rw [e,f]
  simp

/-- Uniform bound on any prefix, with arbitrary ordering, including ties. -/
theorem prefix_mass (S T : Finset G) (D : ℕ) (ρ : ℝ)
    (dp : 0 < D) (rough : D ≤ N.minFac) (rp : 0 < ρ)
    (density : ρ*N ≤ S.card) (small : 2*S.card ≤ N) :
    (∑ x ∈ T, (differences S x : ℝ)) / (S.card:ℝ)^2 ≤
      1 - (max 0 (1 - ((T.card:ℝ)/N)/(2*ρ)))^2 + 1/(2*(D*ρ)^2) := by
  have hn := Nat.le_of_dvd (NeZero.pos N) (Nat.minFac_dvd N)
  have ht : D*(N/N.minFac) ≤ N := by
    rw [mul_comm]
    exact (Nat.mul_le_mul_left _ rough).trans (Nat.div_mul_le_self _ _)
  have cs : (S.image Neg.neg).card = S.card := card_image_of_injective S neg_injective
  simp_rw [difference_rep]
  exact normalize (h:=((N/N.minFac:ℕ):ℝ)) rp (by exact_mod_cast dp)
    (by exact_mod_cast NeZero.pos N) (by positivity) density (by positivity)
    (by exact_mod_cast ht) (by exact_mod_cast rough.trans hn) (prefix_real _ _ _ cs small)

theorem lab (S T : Finset G) (rough : 10000 < N.minFac)
    (density : 560684*N ≤ 5000001*S.card) (small : 2*S.card ≤ N) :
    (∑ x ∈ T, (differences S x : ℝ)) / (S.card:ℝ)^2 ≤
      1 - (max 0 (1 - ((T.card:ℝ)/N)/(2*(560684/5000001))))^2 +
        1/(2*(10000*(560684/5000001))^2) := by
  have den : (560684:ℝ)*N ≤ 5000001*S.card := by exact_mod_cast density
  have b := prefix_mass S T 10000 (560684/5000001) (by decide) rough.le (by norm_num)
    (by linarith only [den]) small
  simpa only [Nat.cast_ofNat] using b

#print axioms prefix_real
#print axioms difference_rep
#print axioms prefix_mass
#print axioms lab
end Queens.Prefix183

namespace Queens.Prefix183
open Finset Poll174
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

/-- Finite layer lower bound. The sets can be prefixes of the cost ordering, but
any pointwise lower approximation by weighted indicators of complements works. -/
theorem layers (S : Finset G) (D : ℕ) (ρ : ℝ)
    (dp : 0 < D) (rough : D ≤ N.minFac) (rp : 0 < ρ)
    (density : ρ*N ≤ S.card) (small : 2*S.card ≤ N)
    (I : Finset ℕ) (T : ℕ → Finset G) (g : ℕ → ℝ) (F : G → ℝ)
    (positive : ∀ i ∈ I, 0 ≤ g i)
    (lower : ∀ x, ∑ i ∈ I, (if x ∈ T i then 0 else g i) ≤ F x) :
    (∑ i ∈ I, g i * ((max 0 (1 - (((T i).card:ℝ)/N)/(2*ρ)))^2 - 1/(2*(D*ρ)^2))) ≤
      (∑ x, (differences S x : ℝ) * F x) / (S.card:ℝ)^2 := by
  let r := fun x => (differences S x : ℝ)
  have cs : (S.image Neg.neg).card = S.card := card_image_of_injective S neg_injective
  have total_r : ∑ x, r x = (S.card:ℝ)^2 := by
    simp_rw [r,difference_rep,← Nat.cast_sum,total,cs,Nat.cast_mul,sq]
  have np : (0:ℝ) < N := by exact_mod_cast NeZero.pos N
  have kp : (0:ℝ) < S.card := lt_of_lt_of_le (by positivity) density
  have bound (i : ℕ) (hi : i ∈ I) :
      g i * ((max 0 (1 - (((T i).card:ℝ)/N)/(2*ρ)))^2 - 1/(2*(D*ρ)^2)) ≤
        (∑ x, r x * (if x ∈ T i then 0 else g i)) / (S.card:ℝ)^2 := by
    have h := prefix_mass S (T i) D ρ dp rough rp density small
    have sub (x : G) : r x * (if x ∈ T i then 0 else g i) =
        g i * (r x - (if x ∈ T i then r x else 0)) := by split <;> ring
    have filter : univ.filter (fun x => x ∈ T i) = T i := by ext;simp
    simp_rw [sub,← mul_sum,sum_sub_distrib,total_r,← sum_filter,filter,
      mul_div_assoc,sub_div,div_self (by positivity : (S.card:ℝ)^2 ≠ 0)]
    exact mul_le_mul_of_nonneg_left (by unfold r;linarith only [h]) (positive i hi)
  refine (sum_le_sum bound).trans ?_
  simp_rw [div_eq_mul_inv]
  rw [← sum_mul,sum_comm]
  simp_rw [← mul_sum]
  exact mul_le_mul_of_nonneg_right (sum_le_sum (fun x _ =>
    mul_le_mul_of_nonneg_left (lower x) (by unfold r;positivity))) (by positivity)

#print axioms layers
end Queens.Prefix183
