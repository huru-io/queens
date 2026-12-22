import Queens.Bounds.Chain178.Triple

namespace Queens.Path180
open Finset Orbit171
variable {N : ℕ}
local notation "G" => ZMod N

private theorem perm4 (f : ℕ → ℝ) {i j k l : ℕ}
    (hi : i ∈ range 4) (hj : j ∈ range 4) (hk : k ∈ range 4) (hl : l ∈ range 4)
    (ij : i ≠ j) (ik : i ≠ k) (il : i ≠ l) (jk : j ≠ k) (jl : j ≠ l) (kl : k ≠ l) :
    ∑ t ∈ range 4, f t = f i + f j + f k + f l := by
  have eq : range 4 = insert i (insert j (insert k {l})) := by
    symm
    apply eq_of_subset_of_card_le
    · simp [insert_subset_iff,hi,hj,hk,hl]
    · simp [ij,ik,il,jk,jl,kl]
  rw [eq,sum_insert (by simp [ij,ik,il]),sum_insert (by simp [jk,jl]),
    sum_insert (by simp [kl]),sum_singleton,add_assoc,add_assoc]

/-- After removing a terminal vertex with a unique outgoing escape, its
predecessor exists, and becomes the unique escape in the remaining subgraph. -/
private theorem peel (rough : 1000 < N.minFac) (r : ℕ → G) (nz : ∀ i ∈ range 4, r i ≠ 0)
    (inj : ∀ i ∈ range 4, ∀ j ∈ range 4, Signed (2*r i) (2*r j) → i=j)
    (S : Finset ℕ) (sub : S ⊆ range 4) (large : 2 ≤ #S) (i : ℕ) (hi : i ∈ S)
    (succ : ∀ j ∈ S.erase i, ∃ k ∈ S, Signed (r k) (2*r j)) :
    ∃ p ∈ S.erase i, Signed (r i) (2*r p) ∧
      ∀ j ∈ (S.erase i).erase p, ∃ k ∈ S.erase i, Signed (r k) (2*r j) := by
  let T := S.erase i
  have st : T ⊆ range 4 := (erase_subset _ _).trans sub
  have pos : 0 < #T := by unfold T;rw [card_erase_of_mem hi];omega
  have esc : ∃ p ∈ T, ∀ x ∈ T, ¬ Signed (r x) (2*r p) := by
    by_contra! closed
    have nxt (j : ℕ) : ∃ k : ℕ, j ∈ T → k ∈ T ∧ Signed (r k) (2*r j) := by
      by_cases h : j ∈ T
      · obtain ⟨k,hk,w⟩ := closed j h
        exact ⟨k,fun _ => ⟨hk,w⟩⟩
      · exact ⟨0,fun e => (h e).elim⟩
    choose f hf using nxt
    obtain ⟨j,hj⟩ := card_pos.mp pos
    have c := large_closed rough r f T j hj (nz j (st hj))
      (fun j h => (hf j h).1) (fun j h => (hf j h).2)
    have d := card_le_card st
    rw [card_range] at d
    omega
  obtain ⟨p,hp,ep⟩ := esc
  have inext : Signed (r i) (2*r p) := by
    obtain ⟨k,hk,w⟩ := succ p hp
    by_cases e : k=i
    · subst k;exact w
    · exact (ep k (mem_erase.mpr ⟨e,hk⟩) w).elim
  refine ⟨p,hp,inext,?_⟩
  intro j hj
  obtain ⟨jp,jt⟩ := mem_erase.mp hj
  obtain ⟨k,hk,w⟩ := succ j jt
  refine ⟨k,mem_erase.mpr ⟨?_,hk⟩,w⟩
  intro e
  subst k
  exact jp (inj j (st jt) p (st hp) (w.symm.trans inext))

/-- Two escaping edges allow a split into lists of two and six. When only
one doubled endpoint escapes, peeling it forces a four-edge path. -/
theorem four (rough : 1000 < N.minFac) (loss : G → ℝ) (sym : ∀ a, loss (-a)=loss a)
    (s : ℕ → ℝ)
    (cost : ∀ (j : ℕ) (r : ℕ → G), (∀ i ∈ range j, r i ≠ 0) →
      (∀ i ∈ range j, ∀ k ∈ range j, r i = r k ∨ r i = -r k → i = k) →
      s j ≤ ∑ i ∈ range j, loss (r i))
    (b : ℝ) (le : b ≤ s 2 + s 6)
    (chain : ∀ a : G, a ≠ 0 → b ≤ loss a + 2*loss (2*a) + 2*loss (2*(2*a)) + 2*loss (2*(2*(2*a))) + loss (2*(2*(2*(2*a)))))
    (r : ℕ → G) (nz : ∀ i ∈ range 4, r i ≠ 0)
    (uniq : ∀ i ∈ range 4, ∀ k ∈ range 4, r i = r k ∨ r i = -r k → i = k) :
    b ≤ ∑ i ∈ range 4, (loss (r i)+loss (2*r i)) := by
  have u : IsUnit (2:G) := by
    simpa using small_unit rough (d:=2) (by decide) (by decide)
  have dn (i : ℕ) (h : i ∈ range 4) : 2*r i ≠ 0 := by
    intro eq
    exact nz i h (u.mul_right_inj.mp (by rw [eq,mul_zero]))
  have du (i : ℕ) (hi : i ∈ range 4) (j : ℕ) (hj : j ∈ range 4)
      (e : Signed (2*r i) (2*r j)) : i=j := by
    apply uniq i hi j hj
    rcases e with e|e
    · left; exact u.mul_right_inj.mp e
    · right; exact u.mul_right_inj.mp (by rw [mul_neg,e])
  obtain ⟨i,hi,ei⟩ := Joint177.escape rough 4 (by decide) (by decide) r nz
  let T := (range 4).erase i
  have cardT : #T = 3 := by rw [show T = _ from rfl,card_erase_of_mem hi,card_range]
  by_cases other : ∃ p ∈ T, ∀ t ∈ range 4, ¬Signed (r t) (2*r p)
  · obtain ⟨p,hp,ep⟩ := other
    obtain ⟨ip,hpr⟩ := mem_erase.mp hp
    have u2 : #(T.erase p) = 2 := by rw [card_erase_of_mem hp,cardT]
    obtain ⟨q,hq⟩ := card_pos.mp (show 0 < #(T.erase p) by omega)
    have u1 : #((T.erase p).erase q) = 1 := by rw [card_erase_of_mem hq,u2]
    obtain ⟨z,hz⟩ := card_pos.mp (show 0 < #((T.erase p).erase q) by omega)
    obtain ⟨pq,qt⟩ := mem_erase.mp hq
    obtain ⟨iq,hqr⟩ := mem_erase.mp qt
    obtain ⟨qz,zp⟩ := mem_erase.mp hz
    obtain ⟨pz,zt⟩ := mem_erase.mp zp
    obtain ⟨iz,hzr⟩ := mem_erase.mp zt
    let v (t : ℕ) := if t < 4 then r t else 2*r (if t=4 then i else p)
    have ix (t : ℕ) : (if t=4 then i else p) ∈ range 4 := by split <;> assumption
    have free (t x : ℕ) (hx : x ∈ range 4) : ¬Signed (r x) (2*r (if t=4 then i else p)) := by
      split
      · exact ei x hx
      · exact ep x hx
    have vn (t : ℕ) (ht : t ∈ range 6) : v t ≠ 0 := by
      unfold v
      split
      · exact nz _ (mem_range.mpr (by omega))
      · exact dn _ (ix t)
    have vu (t : ℕ) (ht : t ∈ range 6) (x : ℕ) (hx : x ∈ range 6)
        (h : Signed (v t) (v x)) : t = x := by
      simp only [mem_range] at ht hx
      by_cases a : t < 4 <;> by_cases c : x < 4 <;> simp only [v,a,c,↓reduceIte] at h
      · exact uniq t (mem_range.mpr a) x (mem_range.mpr c) h
      · exact False.elim (free x t (mem_range.mpr a) h)
      · exact False.elim (free t x (mem_range.mpr c) h.symm)
      · have eq := du _ (ix t) _ (ix x) h
        split at eq <;> split at eq <;> omega
    let w (t : ℕ) := if t=0 then q else z
    have wt (t : ℕ) : w t ∈ range 4 := by unfold w;split <;> assumption
    have a := cost 2 (fun t => 2*r (w t)) (fun t _ => dn _ (wt t))
      (by
        intro t ha x hb e
        have eq := du _ (wt t) _ (wt x) e
        simp only [mem_range] at ha hb
        unfold w at eq
        split at eq <;> split at eq <;> omega)
    have c := cost 6 v vn vu
    rw [sum_range_succ,sum_range_succ] at c
    have eq : ∑ t ∈ range 4, loss (v t) = ∑ t ∈ range 4, loss (r t) :=
      sum_congr rfl (fun t ht => by simp only [v,ite_eq_left (mem_range.mp ht)])
    rw [eq] at c
    simp [v] at c
    norm_num [sum_range_succ,w] at a
    rw [sum_add_distrib,perm4 (fun t => loss (2*r t)) hi hpr hqr hzr
      ip.symm iq.symm iz.symm pq.symm pz.symm qz.symm]
    linarith only [a,c,le]
  push Not at other
  obtain ⟨p,hp,pi,sp⟩ := peel rough r nz du (range 4) Subset.rfl
    (by rw [card_range];decide) i hi other
  have subT : T ⊆ range 4 := erase_subset _ _
  obtain ⟨q,hq,qp,sq⟩ := peel rough r nz du T subT (by omega) p hp sp
  have u2 : #(T.erase p) = 2 := by rw [card_erase_of_mem hp,cardT]
  obtain ⟨z,hz,zq,_⟩ := peel rough r nz du (T.erase p) ((erase_subset _ _).trans subT)
    u2.ge q hq sq
  obtain ⟨ip,hpr⟩ := mem_erase.mp hp
  obtain ⟨pq,qt⟩ := mem_erase.mp hq
  obtain ⟨iq,hqr⟩ := mem_erase.mp qt
  obtain ⟨qz,zp⟩ := mem_erase.mp hz
  obtain ⟨pz,zt⟩ := mem_erase.mp zp
  obtain ⟨iz,hzr⟩ := mem_erase.mp zt
  have eq (x y : G) (h : Signed x y) : loss x = loss y := by
    rcases h with h|h
    · rw [h]
    · rw [h,sym]
  have ezp := qp.trans (zq.mul 2)
  have ezi := pi.trans (ezp.mul 2)
  rw [perm4 _ hi hpr hqr hzr ip.symm iq.symm iz.symm pq.symm pz.symm qz.symm,
    eq _ _ zq,eq _ _ (zq.mul 2),eq _ _ ezp,eq _ _ (ezp.mul 2),
    eq _ _ ezi,eq _ _ (ezi.mul 2)]
  linarith only [chain (r z) (nz z hzr)]

#print axioms four
end Queens.Path180
