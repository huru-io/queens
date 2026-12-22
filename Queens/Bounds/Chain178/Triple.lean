import Queens.Bounds.Chain178.Pair

namespace Queens.Chain178
open Finset Orbit171
variable {N : ℕ}
local notation "G" => ZMod N

private theorem perm (f : ℕ → ℝ) {i j k : ℕ}
    (hi : i ∈ range 3) (hj : j ∈ range 3) (hk : k ∈ range 3)
    (ij : i ≠ j) (ik : i ≠ k) (jk : j ≠ k) :
    ∑ t ∈ range 3, f t = f i + f j + f k := by
  have eq : range 3 = insert i (insert j {k}) := by
    ext t
    simp only [mem_insert,mem_singleton,mem_range] at *
    omega
  rw [eq, sum_insert (by simp [ij,ik]),sum_insert (by simp [jk]),sum_singleton,add_assoc]

/-- With at least two escapes, move both doubled labels to the original
list. Otherwise the two internal arrows form a three-edge chain. -/
theorem triple (rough : 1000 < N.minFac) (loss : G → ℝ) (sym : ∀ a, loss (-a)=loss a)
    (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (b : ℝ) (le : b ≤ s 1 + s 5)
    (chain : ∀ a : G, a ≠ 0 → b ≤ loss a + 2*loss (2*a) + 2*loss (2*(2*a)) + loss (2*(2*(2*a))))
    (r : ℕ → G) (nz : ∀ i ∈ range 3, r i ≠ 0)
    (uniq : ∀ i ∈ range 3, ∀ k ∈ range 3, r i = r k ∨ r i = -r k → i = k) :
    b ≤ ∑ i ∈ range 3, (loss (r i)+loss (2*r i)) := by
  have u : IsUnit (2:G) := by
    simpa using small_unit rough (d:=2) (by decide) (by decide)
  have dn (i : ℕ) (h : i ∈ range 3) : 2*r i ≠ 0 := by
    intro eq
    exact nz i h (u.mul_right_inj.mp (by rw [eq,mul_zero]))
  have du (i : ℕ) (hi : i ∈ range 3) (j : ℕ) (hj : j ∈ range 3)
      (e : Signed (2*r i) (2*r j)) : i=j := by
    apply uniq i hi j hj
    rcases e with e|e
    · left; exact u.mul_right_inj.mp e
    · right; exact u.mul_right_inj.mp (by rw [mul_neg,e])
  obtain ⟨i,hi,ei⟩ := Joint177.escape rough 3 (by decide) (by decide) r nz
  have rest : ∃ j ∈ range 3, ∃ k ∈ range 3, i ≠ j ∧ i ≠ k ∧ j ≠ k := by
    have h := mem_range.mp hi
    simp only [mem_range]
    rcases (show i=0 ∨ i=1 ∨ i=2 by omega) with x|x|x
    · exact ⟨1,by omega,2,by omega,by omega⟩
    · exact ⟨0,by omega,2,by omega,by omega⟩
    · exact ⟨0,by omega,1,by omega,by omega⟩
  obtain ⟨j,hj,k,hk,ij,ik,jk⟩ := rest
  have moves (p q : ℕ) (hp : p ∈ range 3) (hq : q ∈ range 3) (ip : i ≠ p)
      (iq : i ≠ q) (pq : p ≠ q) (ep : ∀ t ∈ range 3, ¬Signed (r t) (2*r p)) :
      b ≤ ∑ t ∈ range 3, (loss (r t)+loss (2*r t)) := by
    let v (t : ℕ) := if t < 3 then r t else 2*r (if t=3 then i else p)
    have ix (t : ℕ) : (if t=3 then i else p) ∈ range 3 := by split <;> assumption
    have free (t x : ℕ) (hx : x ∈ range 3) : ¬Signed (r x) (2*r (if t=3 then i else p)) := by
      split
      · exact ei x hx
      · exact ep x hx
    have vn (t : ℕ) (ht : t ∈ range 5) : v t ≠ 0 := by
      unfold v
      split
      · exact nz _ (mem_range.mpr (by omega))
      · exact dn _ (ix t)
    have vu (t : ℕ) (ht : t ∈ range 5) (x : ℕ) (hx : x ∈ range 5)
        (h : Signed (v t) (v x)) : t = x := by
      simp only [mem_range] at ht hx
      by_cases a : t < 3 <;> by_cases c : x < 3 <;> simp only [v,a,c,↓reduceIte] at h
      · exact uniq t (mem_range.mpr a) x (mem_range.mpr c) h
      · exact False.elim (free x t (mem_range.mpr a) h)
      · exact False.elim (free t x (mem_range.mpr c) h.symm)
      · have eq := du _ (ix t) _ (ix x) h
        split at eq <;> split at eq <;> omega
    have a := cost 1 (fun _ => 2*r q) (fun _ _ => dn q hq)
      (by intro x ha y hb _;simp only [mem_range] at *;omega)
    have c := cost 5 v vn vu
    rw [sum_range_succ,sum_range_succ] at c
    have eq : ∑ t ∈ range 3, loss (v t) = ∑ t ∈ range 3, loss (r t) :=
      sum_congr rfl (fun t ht => by simp only [v,ite_eq_left (mem_range.mp ht)])
    rw [eq] at c
    simp [v] at c
    simp at a
    rw [sum_add_distrib,perm (fun t => loss (2*r t)) hi hp hq ip iq pq]
    linarith only [a,c,le]
  by_cases ej : ∀ t ∈ range 3, ¬Signed (r t) (2*r j)
  · exact moves j k hj hk ij ik jk ej
  by_cases ek : ∀ t ∈ range 3, ¬Signed (r t) (2*r k)
  · exact moves k j hk hj ik ij jk.symm ek
  push Not at ej ek
  obtain ⟨x,hx,jx⟩ := ej
  obtain ⟨y,hy,ky⟩ := ek
  have hs (z : ℕ) (hz : z ∈ range 3) : ¬Signed (r z) (2*r z) := by
    intro h
    exact separate rough (nz z hz) (i:=0) (j:=1) (by decide) (by decide)
      (by simpa only [pow_zero,pow_one,one_mul] using h.symm)
  have ne1 : x ≠ j := by rintro rfl;exact hs _ hx jx
  have ne2 : y ≠ k := by rintro rfl;exact hs _ hy ky
  have ne3 : x ≠ y := by rintro rfl;exact jk (du j hj k hk (jx.symm.trans ky))
  have ne4 : ¬(x=k ∧ y=j) := by
    rintro ⟨rfl,rfl⟩
    have bad := ky.trans (jx.mul 2)
    exact separate rough (nz y hy) (i:=0) (j:=2) (by decide) (by decide)
      (by simpa only [pow_zero,pow_two,one_mul,mul_assoc] using bad.symm)
  have path (p q : ℕ) (hp : p ∈ range 3) (hq : q ∈ range 3) (ip : i ≠ p)
      (iq : i ≠ q) (pq : p ≠ q) (a : Signed (r q) (2*r p)) (c : Signed (r i) (2*r q)) :
      b ≤ ∑ t ∈ range 3, (loss (r t)+loss (2*r t)) := by
    have eq (x y : G) (h : Signed x y) : loss x = loss y := by
      rcases h with h|h
      · rw [h]
      · rw [h,sym]
    have z := c.trans (a.mul 2)
    rw [perm _ hi hp hq ip iq pq,eq _ _ a,eq _ _ (a.mul 2),eq _ _ z,eq _ _ (z.mul 2)]
    linarith only [chain (r p) (nz p hp)]
  have order : (x=k ∧ y=i) ∨ (x=i ∧ y=j) := by
    simp only [mem_range] at hi hj hk hx hy
    omega
  rcases order with ⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact path _ _ hj hk ij ik jk jx ky
  · exact path _ _ hk hj ik ij jk.symm ky jx

#print axioms triple
end Queens.Chain178
