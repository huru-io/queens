import Std

namespace Queens.ThresholdBound

def old (n : Int) := n-1+n%2
def F (N x : Int) := 507*(N-3*x)^2 - 1496*x^2

def admissible (N b : Int) : Prop :=
  0 < b ∧ (b%6 = 1 ∨ b%6 = 5) ∧
    (N-3*(13*b-1) ≤ 0 ∨ F N (13*b-1) ≤ 0)

def least (N b : Int) := admissible N b ∧ ∀ d, admissible N d → b ≤ d

def raw (N : Int) := (322187*N + 1520000 + 19759999) / 19760000
def snap (x : Int) :=
  if x%6 ≤ 1 then x + (1-x%6) else x + (5-x%6)

def choose (N : Int) := snap (raw N)

theorem rounding (N : Int) :
    (choose N % 6 = 1 ∨ choose N % 6 = 5) ∧
    322187*N+1520000 ≤ 1520000*(13*choose N) ∧
    1520000*(13*choose N) < 322187*N+1520000*53 := by
  have step (x : Int) :
      (snap x % 6 = 1 ∨ snap x % 6 = 5) ∧ x ≤ snap x ∧ snap x ≤ x+3 := by
    unfold snap
    split <;> omega
  obtain ⟨modulo,lo,hi⟩ := step (raw N)
  refine ⟨modulo,?_⟩
  unfold choose raw at *
  omega

theorem rational_test {N x : Int} (hx : 0 ≤ x) (hd : 0 ≤ N-3*x)
    (bound : 322187*N ≤ 1520000*x) : F N x ≤ 0 := by
  have h : 322187*(N-3*x) ≤ 553439*x := by omega
  have sq := Int.mul_le_mul h h (by omega) (by omega)
  have id :
      322187^2 * F N x + 50154077 * x^2 =
        507*((322187*(N-3*x))*(322187*(N-3*x)) - (553439*x)*(553439*x)) := by
    unfold F
    grind
  have nn := Int.sq_nonneg x
  omega

theorem choice_ok {N : Int} (large : 441 ≤ N) : admissible N (choose N) := by
  obtain ⟨modulo,lo,_⟩ := rounding N
  refine ⟨by omega,modulo,?_⟩
  by_cases h : N-3*(13*choose N-1) ≤ 0
  · exact Or.inl h
  · exact Or.inr (rational_test (by omega) (by omega) (by omega))

def tripleHalf (n N b t h : Int) :=
  3*(t*t-t%2-2*h*t+2*h*h-2*(13*b)*h+(n-N)*h) + 320*b*b-2

theorem identity (n b t h : Int) :
    1352 * tripleHalf n (2*t+13*b) b t h =
      F (2*t+13*b) (13*b) - 2704 - 4056*(t%2) + 2028*(t+13*b-2*h)^2 +
      4056*((n-(2*t+13*b))*h) := by
  unfold tripleHalf F
  grind

theorem polynomial_bound {N m : Int} (large : 441 ≤ N) (cap : 3*m ≤ N)
    (test : F N (m-1) ≤ 0) : F N m + 1352*N ≤ 0 := by
  by_cases small : 4*m ≤ N
  · have diff : F N m = F N (m-1) - 3042*N+6134*m-3067 := by
      unfold F
      grind
    omega
  · have step : N-3*m ≤ m := by omega
    have sq := Int.mul_le_mul step step (by omega) (by omega)
    have eq : F N m = 507*((N-3*m)*(N-3*m)) - 1496*(m*m) := by
      unfold F
      grind
    have big := Int.mul_le_mul_of_nonneg_right (show 6 ≤ m by omega) (show 0 ≤ m by omega)
    omega

theorem negative {n N b t h : Int} (large : 441 ≤ N)
    (extra : n = N ∨ n = N+1) (center : N = 2*t + 13*b)
    (height : h = (t+13*b)/2) (cap : 3*(13*b) ≤ N)
    (test : F N (13*b-1) ≤ 0) : tripleHalf n N b t h < 0 := by
  have id := identity n b t h
  rw [← center] at id
  have hsq : (t+13*b-2*h)^2 ≤ 1 := by
    have cases : t+13*b-2*h = 0 ∨ t+13*b-2*h = 1 := by omega
    rcases cases with e|e <;> rw [e] <;> decide
  have fee : 3*((n-N)*h) ≤ N := by
    rcases extra with rfl|e
    · simp; omega
    · rw [show n-N = 1 by omega,Int.one_mul]
      omega
  have bound := polynomial_bound large cap test
  omega

private theorem minimum {P : Int → Prop} (pos : ∀ x, P x → 0 < x) (k : Nat)
    (exists_below : ∃ x, P x ∧ x ≤ k) : ∃ x, P x ∧ ∀ y, P y → x ≤ y := by
  induction k with
  | zero =>
    obtain ⟨x,hx,bound⟩ := exists_below
    have := pos x hx
    omega
  | succ k ih =>
    by_cases prev : ∃ x, P x ∧ x ≤ k
    · exact ih prev
    obtain ⟨x,hx,bound⟩ := exists_below
    refine ⟨x,hx,?_⟩
    intro y hy
    by_cases small : y ≤ k
    · exact False.elim (prev ⟨y,hy,small⟩)
    omega

theorem least_exists {N : Int} (large : 441 ≤ N) : ∃ b, least N b :=
  minimum (P:=admissible N) (fun _ h => h.1) (choose N).toNat
    ⟨choose N,choice_ok large,by omega⟩

def tValue (n b : Int) := (old n - 13*b)/2
def hValue (n b : Int) := (tValue n b + 13*b)/2
def amount (n b : Int) := tripleHalf n (old n) b (tValue n b) (hValue n b)

structure Bound (n b : Int) : Prop where
  ok : admissible (old n) b
  cap : 3*(13*b) ≤ old n
  center : old n = 2*tValue n b + 13*b
  height : 13*b ≤ hValue n b
  rational : 1520000*(13*b) < 322187*(old n)+1520000*53
  negative : amount n b < 0
  decimal : 1520000 ≤ n → 250*(13*b) < 53*n

theorem bound {n b : Int} (large : 441 ≤ n)
    (ok : admissible (old n) b) (le : b ≤ choose (old n)) : Bound n b := by
  have N : 441 ≤ old n := by unfold old; omega
  have odd : old n % 2 = 1 := by unfold old; omega
  have extra : n = old n ∨ n = old n + 1 := by unfold old; omega
  have upper := (rounding (old n)).2.2
  have cap : 3*(13*b) ≤ old n := by omega
  obtain ⟨pos,modulo,test⟩ := ok
  have center : old n = 2*tValue n b + 13*b := by unfold tValue; omega
  have passes : F (old n) (13*b-1) ≤ 0 := by omega
  exact ⟨⟨pos,modulo,test⟩,cap,center,by unfold hValue; omega,by omega,
    negative N extra center rfl cap passes,by omega⟩

theorem least_bound {n b : Int} (large : 441 ≤ n) (smallest : least (old n) b) :
    Bound n b :=
  bound large smallest.1 (smallest.2 _ (choice_ok (by unfold old; omega)))

theorem explicit_bound {n : Int} (large : 441 ≤ n) : Bound n (choose (old n)) :=
  bound large (choice_ok (by unfold old; omega)) (Int.le_refl _)

theorem cutoff {n : Int} (large : 1520000 ≤ n) :
    ∃ b, least (old n) b ∧ 3*(13*b) ≤ old n ∧ amount n b < 0 ∧ 250*(13*b) < 53*n := by
  obtain ⟨b,smallest⟩ := least_exists (N:=old n) (by unfold old; omega)
  have hb := least_bound (n:=n) (by omega) smallest
  exact ⟨b,smallest,hb.cap,hb.negative,hb.decimal large⟩

/-- A square-root-free version of m < αN + 53 for the least admissible size. -/
theorem gap {n b : Int} (large : 441 ≤ n) (smallest : least (old n) b) :
    13*b-53 < 0 ∨ (0 ≤ old n - 3*(13*b-53) ∧ 0 < F (old n) (13*b-53)) := by
  have cap := (least_bound large smallest).cap
  by_cases small : 13*b-53 < 0
  · exact Or.inl small
  refine Or.inr ⟨by omega,?_⟩
  have earlier (d : Int) (pos : 0 < d) (modulo : d%6 = 1 ∨ d%6 = 5) (lt : d < b) :
      0 < F (old n) (13*d-1) := by
    apply Int.not_le.mp
    intro test
    have := smallest.2 d ⟨pos,modulo,Or.inr test⟩
    omega
  rcases smallest.1.2.1 with one|five
  · have hi := earlier (b-2) (by omega) (by omega) (by omega)
    have id : F (old n) (13*b-53) = F (old n) (13*(b-2)-1) +
        26*(3042*old n - 6134*(13*(b-2)-1) + 26*3067) := by
      unfold F
      grind
    omega
  · have hi := earlier (b-4) (by omega) (by omega) (by omega)
    rw [show 13*b-53 = 13*(b-4)-1 by omega]
    exact hi

example : choose (old 441) = 11 ∧ amount 441 11 = -22578 := by decide +kernel
example : choose (old 1520000) = 24785 ∧ amount 1520000 24785 = -34318131 := by decide +kernel

#print axioms gap
#print axioms rounding
#print axioms rational_test
#print axioms choice_ok
#print axioms identity
#print axioms polynomial_bound
#print axioms negative
#print axioms least_exists
#print axioms least_bound
#print axioms explicit_bound
#print axioms cutoff

end Queens.ThresholdBound
