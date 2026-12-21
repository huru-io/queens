import Queens.Bounds.SparseDescent

namespace Queens.SparseOrderCut

open Queens.SparseDescent (total mono constant plus minus swap)

variable {m u v L A H E Z ξ d : Int}

/-- Uniform error ξ in either direction costs ξ(m-v+u).
    The breakpoint shifts to Lv = H+ξ. -/
theorem robust (lo : 0 ≤ u) (order : u ≤ v) (hi : v ≤ m)
    (pos : 0 < L) (gap : E+ξ ≤ H) (square : H*H ≤ L*((H-ξ)*m-Z)) :
    min (E*(m-v)) Z + ξ*(m-v+u) ≤ H*(m-u-v) + L*u*v := by
  by_cases high : H+ξ ≤ L*v
  · have a := Int.mul_nonneg lo (Int.sub_nonneg_of_le high)
    have b := Int.mul_nonneg (Int.sub_nonneg_of_le gap) (Int.sub_nonneg_of_le hi)
    have c := Int.min_le_left (E*(m-v)) Z
    grind
  · have a := Int.mul_nonneg (Int.sub_nonneg_of_le order) (show 0 ≤ H+ξ-L*v by omega)
    have t : 0 ≤ (H-L*v)*(H-L*v) := by
      by_cases e : 0 ≤ H-L*v
      · exact Int.mul_nonneg e e
      have := Int.mul_nonneg (show 0 ≤ -(H-L*v) by omega) (show 0 ≤ -(H-L*v) by omega)
      grind
    have b : Z ≤ H*(m-v-v)+L*v*v-ξ*m := by
      apply Int.le_of_mul_le_mul_left _ pos
      grind
    have c := Int.min_le_right (E*(m-v)) Z
    grind

theorem cut (lo : 0 ≤ u) (order : u ≤ v) (hi : v ≤ m)
    (pos : 0 < L) (gap : E ≤ H) (square : H*H ≤ L*(H*m-Z)) :
    min (E*(m-v)) Z ≤ H*(m-u-v) + L*u*v := by
  simpa using robust (H:=H) (ξ:=0) (Z:=Z) lo order hi pos (by simpa using gap)
    (by simpa using square)

theorem demand {kept : Int} (lo : 0 ≤ u) (order : u ≤ v) (hi : v ≤ m)
    (pos : 0 < L) (gap : E+ξ ≤ A-d) (square : (A-d)*(A-d) ≤ L*((A-d-ξ)*m-Z))
    (cap : (A-ξ)*(m-v)-(A+ξ)*u+L*u*v-min (E*(m-v)) Z ≤ kept) :
    d*(m-u-v) ≤ kept := by
  have c := robust lo order hi pos gap square
  grind

variable {R C : Type}

def mass (xs : List R) (ys : List C) (w : R → C → Int) :=
  total xs fun r => total ys (w r)

theorem append {T : Type} (xs ys : List T) (f : T → Int) :
    total (xs ++ ys) f = total xs f + total ys f := by
  simp [total]

theorem row_append (xs us : List R) (ys : List C) (w : R → C → Int) :
    mass (xs ++ us) ys w = mass xs ys w + mass us ys w := by
  unfold mass
  rw [append]

theorem col_append (xs : List R) (ys vs : List C) (w : R → C → Int) :
    mass xs (ys ++ vs) w = mass xs ys w + mass xs vs w := by
  unfold mass
  simp only [append,plus]

theorem difference (xs : List R) (ys : List C) (w f : R → C → Int) :
    mass xs ys (fun r c => w r c - f r c) = mass xs ys w - mass xs ys f := by
  unfold mass
  simp only [minus]

theorem complement (xs us : List R) (ys vs : List C) (w : R → C → Int)
    (cols : ∀ c ∈ ys, A-ξ ≤ total (xs ++ us) (fun r => w r c))
    (rows : ∀ r ∈ us, total (ys ++ vs) (w r) ≤ A+ξ)
    (floor : ∀ r ∈ us, ∀ c ∈ vs, L ≤ w r c) :
    (A-ξ)*ys.length - (A+ξ)*us.length + L*us.length*vs.length ≤ mass xs ys w := by
  have cy : (A-ξ)*ys.length ≤ mass (xs ++ us) ys w := by
    unfold mass
    rw [swap,Int.mul_comm,←constant ys]
    exact mono _ _ _ cols
  have ru : mass us (ys ++ vs) w ≤ (A+ξ)*us.length := by
    unfold mass
    rw [Int.mul_comm,←constant us]
    exact mono _ _ _ rows
  have uv : L*us.length*vs.length ≤ mass us vs w := by
    unfold mass
    rw [Int.mul_comm L,Int.mul_assoc,←constant us]
    apply mono
    intro r hr
    rw [Int.mul_comm,←constant vs]
    exact mono _ _ _ (floor r hr)
  rw [row_append] at cy
  rw [col_append] at ru
  omega

theorem nonneg (xs : List R) (ys : List C) (f : R → C → Int)
    (hf : ∀ r ∈ xs, ∀ c ∈ ys, 0 ≤ f r c) : 0 ≤ mass xs ys f := by
  have z (rs : List R) (cs : List C) : mass rs cs (fun _ _ => 0) = 0 := by
    simp [mass,constant]
  refine Int.le_trans (Int.le_of_eq (z xs ys).symm) ?_
  apply mono
  intro r hr
  exact mono _ _ _ (hf r hr)

theorem charge (xs us : List R) (ys vs : List C) (f : R → C → Int)
    (hf : ∀ r ∈ xs ++ us, ∀ c ∈ ys ++ vs, 0 ≤ f r c)
    (localCap : ∀ c ∈ ys, total (xs ++ us) (fun r => f r c) ≤ E)
    (globalCap : mass (xs ++ us) (ys ++ vs) f ≤ Z) :
    mass xs ys f ≤ min (E*ys.length) Z := by
  have z : 0 ≤ mass us ys f := nonneg _ _ _ (fun r hr c hc =>
    hf r (List.mem_append.mpr (.inr hr)) c (List.mem_append.mpr (.inl hc)))
  have z' : 0 ≤ mass (xs ++ us) vs f := nonneg _ _ _ (fun r hr c hc =>
    hf r hr c (List.mem_append.mpr (.inr hc)))
  have t : mass (xs ++ us) ys f ≤ E*ys.length := by
    unfold mass
    rw [swap,Int.mul_comm,←constant ys]
    exact mono _ _ _ localCap
  rw [col_append,row_append] at globalCap
  rw [row_append] at t
  omega

/-- xs,ys are the two kept sets and us,vs their complements.
    w is the full template and f the mass removed at each position. -/
theorem rectangle (xs us : List R) (ys vs : List C) (w f : R → C → Int)
    (cols : ∀ c ∈ ys, A-ξ ≤ total (xs ++ us) (fun r => w r c))
    (rows : ∀ r ∈ us, total (ys ++ vs) (w r) ≤ A+ξ)
    (floor : ∀ r ∈ us, ∀ c ∈ vs, L ≤ w r c)
    (hf : ∀ r ∈ xs ++ us, ∀ c ∈ ys ++ vs, 0 ≤ f r c)
    (localCap : ∀ c ∈ ys, total (xs ++ us) (fun r => f r c) ≤ E)
    (globalCap : mass (xs ++ us) (ys ++ vs) f ≤ Z)
    (totalR : (xs.length : Int) + us.length = m) (totalC : (ys.length : Int) + vs.length = m)
    (order : us.length ≤ vs.length) (pos : 0 < L)
    (gap : E+ξ ≤ A-d) (square : (A-d)*(A-d) ≤ L*((A-d-ξ)*m-Z)) :
    d*((xs.length : Int)+ys.length-m) ≤ mass xs ys (fun r c => w r c - f r c) := by
  have a := complement xs us ys vs w cols rows floor
  have b := charge xs us ys vs f hf localCap globalCap
  rw [difference,show (xs.length:Int)+ys.length-m = m-us.length-vs.length by omega]
  apply demand (A:=A) (E:=E) (ξ:=ξ) (Z:=Z) (by omega) (by omega) (by omega) pos gap square
  rw [show m-(vs.length:Int) = ys.length by omega]
  omega

/-- The full two-sided version requires no ordering of the cut sizes. -/
theorem either_side (xs us : List R) (ys vs : List C) (w f : R → C → Int)
    (cols : ∀ c ∈ ys ++ vs, A-ξ ≤ total (xs ++ us) (fun r => w r c) ∧
      total (xs ++ us) (fun r => w r c) ≤ A+ξ)
    (rows : ∀ r ∈ xs ++ us, A-ξ ≤ total (ys ++ vs) (w r) ∧ total (ys ++ vs) (w r) ≤ A+ξ)
    (floor : ∀ r ∈ us, ∀ c ∈ vs, L ≤ w r c)
    (hf : ∀ r ∈ xs ++ us, ∀ c ∈ ys ++ vs, 0 ≤ f r c)
    (colCap : ∀ c ∈ ys, total (xs ++ us) (fun r => f r c) ≤ E)
    (rowCap : ∀ r ∈ xs, total (ys ++ vs) (f r) ≤ E)
    (globalCap : mass (xs ++ us) (ys ++ vs) f ≤ Z)
    (totalR : (xs.length : Int) + us.length = m) (totalC : (ys.length : Int) + vs.length = m)
    (pos : 0 < L) (gap : E+ξ ≤ A-d) (square : (A-d)*(A-d) ≤ L*((A-d-ξ)*m-Z)) :
    d*((xs.length : Int)+ys.length-m) ≤ mass xs ys (fun r c => w r c - f r c) := by
  by_cases ord : us.length ≤ vs.length
  · exact rectangle xs us ys vs w f (fun c hc => (cols c (List.mem_append.mpr (.inl hc))).1)
      (fun r hr => (rows r (List.mem_append.mpr (.inr hr))).2) floor hf colCap globalCap
      totalR totalC ord pos gap square
  · unfold mass at globalCap ⊢
    rw [swap] at globalCap
    rw [swap,Int.add_comm]
    exact rectangle ys vs xs us (fun c r => w r c) (fun c r => f r c)
      (fun r hr => (rows r (List.mem_append.mpr (.inl hr))).1)
      (fun c hc => (cols c (List.mem_append.mpr (.inr hc))).2)
      (fun c hc r hr => floor r hr c hc) (fun c hc r hr => hf r hr c hc)
      rowCap globalCap totalC totalR (by omega) pos gap square

#print axioms robust
#print axioms cut
#print axioms demand
#print axioms complement
#print axioms charge
#print axioms rectangle

#print axioms either_side
end Queens.SparseOrderCut
