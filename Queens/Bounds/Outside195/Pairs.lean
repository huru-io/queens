import Queens.Bounds.Connect192.Graph

namespace Queens.Outside195
open Finset Mask173
noncomputable section
variable {N : ℕ} [NeZero N]
local notation "G" => ZMod N

def out (a b c d : G) : Finset G := {a+b,a-b,c+d,c-d}

theorem budget (S A : Finset G) (dense : 560684*N ≤ 5000001*#S)
    (sign : ∀ x ∈ A, -x ∉ A) : ∑ x ∈ A, nu S x ^ 2 ≤ 7917681/2000000 := by
  let B := A.image (fun x => -x)
  have nz : 0 ∉ A := fun h => sign _ h (by simpa using h)
  have sub : A ∪ B ⊆ univ.erase (0:G) := by
    intro x hx
    refine mem_erase.mpr ⟨?_,mem_univ _⟩
    intro e
    subst x
    rcases mem_union.mp hx with a|b
    · exact nz a
    · obtain ⟨z,hz,eq⟩ := mem_image.mp b
      exact nz ((neg_eq_zero.mp eq) ▸ hz)
  have dis : Disjoint A B := by
    rw [disjoint_left]
    intro x hx hd
    obtain ⟨y,hy,rfl⟩ := mem_image.mp hd
    exact sign y hy hx
  have h := (sum_le_sum_of_subset_of_nonneg (f:=fun x => (nu S x)^2) sub
    (fun _ _ _ => sq_nonneg _)).trans (Connect192.budget S dense)
  rw [sum_union dis] at h
  have e : ∑ x ∈ B, (nu S x)^2 = ∑ x ∈ A, (nu S x)^2 := by
    unfold B
    rw [sum_image (fun i _ j _ g => neg_inj.mp g)]
    simp only [Connect192.sym]
  linarith only [h,e]

theorem triple (S A : Finset G) (pos : 0 < #S) (size : #A = 5)
    (total : 4104/1000 ≤ ∑ x ∈ A, nu S x)
    (a b c : G) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A)
    (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c) :
    2104/1000 ≤ nu S a + nu S b + nu S c := by
  have ub (k : G) : nu S k ≤ 1 := by
    refine (Arc175.nu_le S pos k).trans ?_
    rw [nu,maskZero,Complex.norm_natCast,div_self (by positivity)]
  have sub : ({a,b,c} : Finset G) ⊆ A := by
    exact insert_subset ha (insert_subset hb (singleton_subset_iff.mpr hc))
  have le := sum_le_sum (s:=A \ {a,b,c}) (fun x _ => ub x)
  rw [sum_const,card_sdiff_of_subset sub, size,card_insert_of_notMem (by simp [ab,ac]),
    card_insert_of_notMem (by simp [bc]),card_singleton] at le
  have sum := sum_sdiff sub (f:=nu S)
  rw [sum_insert (by simp [ab,ac]),sum_insert (by simp [bc]),sum_singleton] at sum
  norm_num at le
  linarith only [total,sum,le]

omit [NeZero N] in
theorem fourOut (a b c d : G) (four : #(out a b c d) = 4) :
    a+b ∉ ({a-b,c+d,c-d} : Finset G) ∧
    a-b ∉ ({c+d,c-d} : Finset G) ∧ c+d ∉ ({c-d} : Finset G) := by
  unfold out at four
  have i := card_insert_le (a+b) ({a-b,c+d,c-d} : Finset G)
  have j := card_insert_le (a-b) ({c+d,c-d} : Finset G)
  have k := card_insert_le (c+d) ({c-d} : Finset G)
  rw [card_singleton] at k
  refine ⟨fun h => ?_,fun h => ?_,fun h => ?_⟩
  · rw [card_insert_of_mem h] at four;omega
  · rw [card_insert_of_mem h] at i;omega
  · rw [card_insert_of_mem h,card_singleton] at j;omega

theorem exclude (S A : Finset G) (dense : 560684*N ≤ 5000001*#S) (size : #A = 5)
    (floor : ∀ x ∈ A, 682/1000 ≤ nu S x)
    (total : 4104/1000 ≤ ∑ x ∈ A, nu S x)
    (a b c d : G) (ha : a ∈ A) (hb : b ∈ A) (hc : c ∈ A) (hd : d ∈ A)
    (four : #(out a b c d) = 4) (apart : Disjoint A (out a b c d))
    (sign : ∀ x ∈ A ∪ out a b c d, -x ∉ A ∪ out a b c d) : False := by
  have pos : 0 < #S := by have := NeZero.pos N; omega
  obtain ⟨i,j,k⟩ := fourOut a b c d four
  have nz : (0:G) ∉ A ∪ out a b c d := fun h => sign _ h (by simpa using h)
  have ab : a ≠ b := by intro eq;apply nz;simp [out,eq]
  have cd : c ≠ d := by intro eq;apply nz;simp [out,eq]
  have ne : a+b ≠ c+d := fun e => i (by simp [e])
  have pick : (a ≠ c ∧ b ≠ c) ∨ (a ≠ d ∧ b ≠ d) := by
    have rev : a+b ≠ d+c := by rwa [add_comm d c]
    grind
  have low : 2786/1000 ≤ nu S a + nu S b + nu S c + nu S d := by
    rcases pick with h|h
    · linarith only [triple S A pos size total a b c ha hb hc ab h.1 h.2,floor d hd]
    · linarith only [triple S A pos size total a b d ha hb hd ab h.1 h.2,floor c hc]
  have charge : 1572/1000 ≤ ∑ x ∈ out a b c d, nu S x := by
    rw [out,sum_insert i,sum_insert j,sum_insert k,sum_singleton]
    linarith only [low,Off189.strip S pos a b,Off189.strip S pos c d]
  have h := budget S _ dense sign
  rw [sum_union apart] at h
  have p := Connect192.tangent S A (8208/10000)
  have q := Connect192.tangent S (out a b c d) (393/1000)
  rw [size] at p
  rw [four] at q
  norm_num at p q
  linarith only [p,q,charge,total,h]

#print axioms budget
#print axioms triple
#print axioms fourOut
#print axioms exclude
end
end Queens.Outside195
