import Queens.Bounds.Double195.Order
namespace Queens.Shape198
open Finset Double195

def Core (A : Finset ℕ) : Prop :=
  (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ A = {x,2*x,y,x+y,2*x+y}) ∨
  (∃ x y : ℕ, 0 < y ∧ y < x ∧ A = {x,2*x,y,x-y,2*x-y}) ∨
  (∃ x y : ℕ, 0 < y ∧ y < x ∧ A = {x,2*x,y,2*x-y,x+y})

def Families (A : Finset ℕ) : Prop :=
  (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ A = {x,2*x,y,x+y,2*x+y}) ∨
  (∃ x y : ℕ, 0 < y ∧ y < x ∧ A = {x,2*x,y,x-y,2*x-y}) ∨
  (∃ x y : ℕ, 0 < y ∧ y < x ∧ A = {x,2*x,y,2*x-y,x+y}) ∨
  (∃ x y : ℕ, 0 < x ∧ 0 < y ∧ y < 4*x ∧ A = {x,2*x,3*x,4*x,y})

theorem fourth (A : Finset ℕ) (lock : Locked A) (x y : ℕ)
    (xp : 0 < x) (yp : 0 < y) (low : y < 4*x)
    (n1 : y ≠ x) (n2 : y ≠ 2*x) (n3 : y ≠ 3*x)
    (memA : ∀ z, z ∈ A ↔ z = x ∨ z = 2*x ∨ z = 3*x ∨ z = 4*x ∨ z = y) : False := by
  have Y : y ∈ A := (memA y).mpr (by omega)
  have hit (k : ℕ) (hk : k ∈ A) (ne : y ≠ k) :
      Hit A (4*x+y) (4*x-y) (k+y) (k-y+(y-k)) := by
    have p := lock _ ((memA (4*x)).mpr (by omega)) y Y
    rcases lt_or_gt_of_ne ne with h|h
    · rw [Nat.sub_eq_zero_of_le h.le,add_zero]
      exact p k hk y Y low h
    · rw [Nat.sub_eq_zero_of_le h.le,zero_add,add_comm k y]
      exact p y Y k hk low h
  have a := hit (3*x) ((memA _).mpr (by omega)) n3
  have b := hit (2*x) ((memA _).mpr (by omega)) n2
  simp only [Hit,memA] at a b
  have which : 2*y = x ∨ 2*y = 3*x ∨ 2*y = 7*x := by omega
  clear a
  omega

theorem noThird (A : Finset ℕ) (len : #A = 5) (lock : Locked A) (x y : ℕ)
    (xp : 0 < x) (yp : 0 < y) (low : y < 4*x) (eq : A = {x,2*x,3*x,4*x,y}) : False := by
  have ne : y ∉ ({x,2*x,3*x,4*x} : Finset ℕ) := by
    intro h
    have same : A = {x,2*x,3*x,4*x} := by
      rw [eq]
      ext z
      simp only [mem_insert,mem_singleton] at h ⊢
      omega
    rw [same] at len
    have bound : #({x,2*x,3*x,4*x} : Finset ℕ) ≤ 4 := card_le_four
    omega
  simp only [mem_insert,mem_singleton] at ne
  exact fourth A lock x y xp yp low (by omega) (by omega) (by omega)
    (by intro z;rw [eq];simp)

theorem second (A : Finset ℕ) (len : #A = 5) (lock : Locked A) (x y : ℕ)
    (yp : 0 < y) (low : y < x) (eq : A = {x,2*x,y,2*x-y,x+y}) :
    3*y = x ∨ 3*y = 2*x := by
  have ne : 2*x-y ≠ x+y := by
    intro e
    rw [eq,e,insert_eq_of_mem (mem_singleton_self (x+y))] at len
    have bound : #({x,2*x,y,x+y} : Finset ℕ) ≤ 4 := card_le_four
    omega
  have h : 2*x ∈ A := by simp [eq]
  have i : x+y ∈ A := by simp [eq]
  have j : 2*x-y ∈ A := by simp [eq]
  have p := lock _ h _ i
  rcases lt_or_gt_of_ne ne with e|e
  · have q := p _ i _ j (by omega) e
    simp only [Hit,eq,mem_insert,mem_singleton] at q
    omega
  · have q := p _ j _ i (by omega) e
    simp only [Hit,eq,mem_insert,mem_singleton] at q
    omega

theorem fixed (A : Finset ℕ) (len : #A = 5) (lock : Locked A)
    (u v y : ℕ) (vp : 0 < v) (vu : v < u) (yp : 0 < y) (ym : y < 2*u)
    (eq : A = {u,2*u,v,2*u-v,y}) : Core A := by
  have ne : y ∉ ({u,2*u,v,2*u-v} : Finset ℕ) := by
    intro h
    have same : A = {u,2*u,v,2*u-v} := by
      rw [eq]
      ext z
      simp only [mem_insert,mem_singleton] at h ⊢
      omega
    rw [same] at len
    have bound : #({u,2*u,v,2*u-v} : Finset ℕ) ≤ 4 := card_le_four
    omega
  simp only [mem_insert,mem_singleton] at ne
  have h := lock (2*u) (by simp [eq]) y (by simp [eq]) u (by simp [eq]) v (by simp [eq]) ym vu
  simp only [Hit,eq,mem_insert,mem_singleton] at h
  have cases : y = u-v ∨ y = u+v ∨ u = 2*v := by omega
  clear h
  rcases cases with rfl|rfl|rfl
  · refine .inr (.inl ⟨u,v,vp,vu,?_⟩)
    rw [eq];ext z;simp only [mem_insert,mem_singleton];omega
  · exact .inr (.inr ⟨u,v,vp,vu,eq⟩)
  · exfalso
    refine noThird A len lock v y vp yp (by omega) ?_
    rw [eq];ext z;simp only [mem_insert,mem_singleton];omega

theorem full (A : Finset ℕ) (lock : Locked A)
    (a b c d m : ℕ) (ap : 0 < a) (ab : a < b) (bc : b < c) (cd : c < d)
    (ad : a+d = m) (bc' : b+c = m)
    (memA : ∀ z, z ∈ A ↔ z = a ∨ z = b ∨ z = c ∨ z = d ∨ z = m) : Core A := by
  have hd := (memA d).mpr (by omega)
  have h := lock d hd c ((memA c).mpr (by omega)) d hd b ((memA b).mpr (by omega)) cd (by omega)
  simp only [Hit,memA] at h
  have cases : b = 2*a ∨ c = 2*a ∨ c = a+b := by omega
  clear h
  left
  rcases cases with f|f|f
  · refine ⟨a,c,ap,by omega,?_⟩
    ext z;simp only [memA,mem_insert,mem_singleton];omega
  · refine ⟨a,b,ap,by omega,?_⟩
    ext z;simp only [memA,mem_insert,mem_singleton];omega
  · refine ⟨b,a,by omega,ap,?_⟩
    ext z;simp only [memA,mem_insert,mem_singleton];omega
set_option maxHeartbeats 9000000 in
theorem classify_strong (A : Finset ℕ) (len : #A = 5) (pos : ∀ x ∈ A, 0 < x)
    (lock : Locked A) : Core A := by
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
  have cases : (a+d=m ∧ b+c=m) ∨ (b+d=m ∧ 2*c=m) ∨ (a+d=m ∧ 2*c=m) ∨
      (a+d=m ∧ 2*b=m) ∨ (a+c=m ∧ 2*b=m) := by
    simp only [memA] at u v w x y z
    omega
  clear u v w x y z
  rcases cases with h|h|h|h|h
  · exact full A lock a b c d m ap ab bc cd h.1 h.2 memA
  · refine fixed A len lock c b a (by omega) bc ap (by omega) ?_
    ext t;simp only [memA,mem_insert,mem_singleton];omega
  · refine fixed A len lock c a b ap (by omega) (by omega) (by omega) ?_
    ext t;simp only [memA,mem_insert,mem_singleton];omega
  · refine fixed A len lock b a c ap ab (by omega) (by omega) ?_
    ext t;simp only [memA,mem_insert,mem_singleton];omega
  · refine fixed A len lock b a d ap ab (by omega) (by omega) ?_
    ext t;simp only [memA,mem_insert,mem_singleton];omega

theorem classify (A : Finset ℕ) (len : #A = 5) (pos : ∀ x ∈ A, 0 < x)
    (lock : Locked A) : Families A := by
  rcases classify_strong A len pos lock with h|h|h
  · exact .inl h
  · exact .inr (.inl h)
  · exact .inr (.inr (.inl h))

#print axioms noThird
#print axioms second
#print axioms fixed
#print axioms full
#print axioms classify_strong
#print axioms classify
end Queens.Shape198
