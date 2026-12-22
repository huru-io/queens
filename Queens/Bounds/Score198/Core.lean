import Queens.Bounds.Double195.Lift

namespace Queens.Score198
open Finset Mask173 Double195 Six192
noncomputable section

def gap (a b : ℕ) := a-b + (b-a)

structure Profile (N : ℕ) (f : ℕ → ℝ) : Prop where
  strip : ∀ a b, 2 * (f a + f b) - 2 ≤ f (a+b) + f (gap a b)
  mass : ∀ A : Finset ℕ, (∀ x ∈ A, 0 < x ∧ 2*x < N) →
    ∑ x ∈ A, (f x)^2 ≤ 7917681/2000000

variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def signal (S : Finset G) (u : G) (a : ℕ) := nu S (u * a)

theorem profile (S : Finset G) (dense : 560684*N ≤ 5000001*#S)
    (t u : G) (inv : t*u = 1) : Profile N (signal S u) := by
  have pos : 0 < #S := by have := NeZero.pos N; omega
  constructor
  · intro a b
    unfold signal
    rw [Nat.cast_add,mul_add u]
    rcases le_total b a with ab|ab
    · rw [show gap a b = a-b from by unfold gap; omega,Nat.cast_sub ab,mul_sub]
      linarith only [Off189.strip S pos (u*a) (u*b)]
    · rw [show gap a b = b-a from by unfold gap; omega,Nat.cast_sub ab,mul_sub,add_comm (u*(a:G))]
      linarith only [Off189.strip S pos (u*b) (u*a)]
  · intro A low
    let F := fun a : ℕ => u*(a:G)
    have key (a) (ha : a ∈ A) : slot t (F a) = a := by
      have := low a ha
      simp only [slot,F,← mul_assoc,inv,one_mul,ZMod.val_natCast,Nat.mod_eq_of_lt (by omega : a < N)]
    have inj : Set.InjOn F ↑A := fun a ha b hb eq => by
      rw [← key a ha,← key b hb,eq]
    have h := budget S dense t (A.image F) (by
      intro y hy
      obtain ⟨a,ha,rfl⟩ := mem_image.mp hy
      change 0 < slot t (F a) ∧ 2*slot t (F a) < N
      rw [key a ha]; exact low a ha)
    rw [sum_image inj] at h
    exact h

def score (f : ℕ → ℝ) (a b c d e : ℕ) :=
  3*f a + 5*f b + 5*f c + 5*f d + 3*f e +
  f (a+d) + f (gap a d) + f (d+c) + f (gap d c) +
  f (c+b) + f (gap c b) + f (b+e) + f (gap b e) +
  2*f (e+a) + 2*f (gap e a)

omit [NeZero N] in
theorem necessary {f : ℕ → ℝ} (p : Profile N f) (a b c d e : ℕ)
    (high : 4104/1000 ≤ f a + f b + f c + f d + f e) :
    24936/1000 ≤ score f a b c d e := by
  unfold score
  linarith only [high,p.strip a d,p.strip d c,p.strip c b,p.strip b e,p.strip e a]

#print axioms profile
#print axioms necessary
end
end Queens.Score198

namespace Queens.Score198
open Finset

theorem list_sum (f : ℕ → ℝ) (L : List ℕ) (nd : L.Nodup) :
    ∑ i ∈ L.toFinset, f i = (L.map f).sum := by
  induction L with
  | nil => simp
  | cons a l ih =>
    obtain ⟨n,h⟩ := List.nodup_cons.mp nd
    rw [List.toFinset_cons,sum_insert (by simpa using n),ih h]
    simp

theorem list_mass {N : ℕ} {f : ℕ → ℝ} (p : Profile N f)
    (L : List ℕ) (nd : L.Nodup) (small : ∀ i ∈ L, 0 < i ∧ 2*i < N) :
    (L.map (fun i => (f i)^2)).sum ≤ 7917681/2000000 := by
  rw [← list_sum _ L nd]
  exact p.mass _ (by simpa using small)

theorem nd5 {a b c d e : ℕ} (len : #({a,b,c,d,e} : Finset ℕ) = 5) :
    [a,b,c,d,e].Nodup := by
  have i := card_insert_le a ({b,c,d,e} : Finset ℕ)
  have j := card_insert_le b ({c,d,e} : Finset ℕ)
  have k := card_insert_le c ({d,e} : Finset ℕ)
  have l := card_insert_le d ({e} : Finset ℕ)
  rw [card_singleton] at l
  have x : a ∉ ({b,c,d,e} : Finset ℕ) := by intro h; rw [card_insert_of_mem h] at len; omega
  have y : b ∉ ({c,d,e} : Finset ℕ) := by intro h; rw [card_insert_of_mem h] at i; omega
  have z : c ∉ ({d,e} : Finset ℕ) := by intro h; rw [card_insert_of_mem h] at j; omega
  have w : d ∉ ({e} : Finset ℕ) := by intro h; rw [card_insert_of_mem h,card_singleton] at k; omega
  simp only [mem_insert,mem_singleton] at x y z w
  simp [x,y,z,w,List.nodup_cons]

#print axioms list_mass
#print axioms nd5
end Queens.Score198
