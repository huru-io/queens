import Queens.Bounds.Six192.Final

namespace Queens.Double195
open Finset

def Hit (A : Finset ℕ) (p q r s : ℕ) : Prop :=
  p ∈ A ∨ q ∈ A ∨ r ∈ A ∨ s ∈ A ∨
  p = q ∨ p = r ∨ p = s ∨ q = r ∨ q = s ∨ r = s

def Locked (A : Finset ℕ) : Prop :=
  ∀ a ∈ A, ∀ b ∈ A, ∀ c ∈ A, ∀ d ∈ A, b < a → d < c →
    Hit A (a+b) (a-b) (c+d) (c-d)

theorem mirrors (A : Finset ℕ) (lock : Locked A) (pos : ∀ x ∈ A, 0 < x)
    (m : ℕ) (hm : m ∈ A) (top : ∀ x ∈ A, x ≤ m)
    (a b : ℕ) (ha : a ∈ A) (hb : b ∈ A) (lt : a < b) (last : b < m) :
    m-a ∈ A ∨ m-b ∈ A := by
  have h := lock m hm a ha m hm b hb (by omega) last
  have aa := pos a ha
  have n : m+a ∉ A := fun k => (by have := top _ k; omega)
  have n' : m+b ∉ A := fun k => (by have := top _ k; omega)
  unfold Hit at h
  rcases h with h|h|h|h|h
  · contradiction
  · exact .inl h
  · contradiction
  · exact .inr h
  · omega

set_option maxHeartbeats 2500000 in
theorem forced (A : Finset ℕ) (len : #A = 5) (pos : ∀ x ∈ A, 0 < x)
    (lock : Locked A) : ∃ x ∈ A, x+x ∈ A := by
  let f := A.orderEmbOfFin len
  let a := f 0
  let b := f 1
  let c := f 2
  let d := f 3
  let m := f 4
  have ha : a ∈ A := A.orderEmbOfFin_mem len 0
  have hb : b ∈ A := A.orderEmbOfFin_mem len 1
  have hc : c ∈ A := A.orderEmbOfFin_mem len 2
  have hd : d ∈ A := A.orderEmbOfFin_mem len 3
  have hm : m ∈ A := A.orderEmbOfFin_mem len 4
  have ab : a < b := f.strictMono (by decide : (0:Fin 5) < 1)
  have bc : b < c := f.strictMono (by decide : (1:Fin 5) < 2)
  have cd : c < d := f.strictMono (by decide : (2:Fin 5) < 3)
  have dm : d < m := f.strictMono (by decide : (3:Fin 5) < 4)
  have ap := pos a ha
  have memA (x : ℕ) : x ∈ A ↔ x = a ∨ x = b ∨ x = c ∨ x = d ∨ x = m := by
    refine ⟨fun hx => ?_,by rintro (rfl|rfl|rfl|rfl|rfl) <;> assumption⟩
    have sub : x ∈ univ.image f := by rw [show univ.image f = A from A.image_orderEmbOfFin_univ len]; exact hx
    obtain ⟨i,_,rfl⟩ := mem_image.mp sub
    fin_cases i <;> simp [a,b,c,d,m]
  have top : ∀ x ∈ A, x ≤ m := by intro x hx; rw [memA] at hx; omega
  have p := mirrors A lock pos m hm top
  have u := p a b ha hb ab (by omega)
  have v := p a c ha hc (by omega) (by omega)
  have w := p a d ha hd (by omega) dm
  have x := p b c hb hc bc (by omega)
  have y := p b d hb hd (by omega) dm
  have z := p c d hc hd cd dm
  by_contra! no
  have na := no a ha
  have nb := no b hb
  have nc := no c hc
  have nd := no d hd
  simp only [memA] at u v w x y z na nb nc nd
  have pair : a+d = m ∧ b+c = m := by omega
  clear u v w x y z
  have bad := lock d hd c hc d hd b hb cd (by omega)
  simp only [Hit,memA] at bad
  omega

#print axioms mirrors
#print axioms forced
end Queens.Double195
