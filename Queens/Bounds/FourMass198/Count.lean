import Mathlib.Tactic.Linarith
namespace Queens.FourMass198

def tally (a b c d : ℕ) : ℕ :=
  (if 2*a = b then 1 else 0) +
  (if 2*a = c then 1 else 0) +
  (if 2*a = d then 1 else 0) +
  (if a+b = c then 3 else 0) +
  (if a+b = d then 3 else 0) +
  (if a+c = d then 3 else 0) +
  (if 2*b = c then 1 else 0) +
  (if 2*b = d then 1 else 0) +
  (if b+c = d then 3 else 0) +
  (if 2*c = d then 1 else 0) +
  (if 2*a+b = c then 1 else 0) +
  (if 2*a+b = d then 1 else 0) +
  (if a+2*b = c then 1 else 0) +
  (if a+2*b = d then 1 else 0) +
  (if a+b+c = d then 3 else 0) +
  (if a+c = 2*b then 1 else 0) +
  (if a+d = 2*b then 1 else 0) +
  (if a+d = b+c then 3 else 0) +
  (if 2*a+c = d then 1 else 0) +
  (if a+2*c = d then 1 else 0) +
  (if a+d = 2*c then 1 else 0) +
  (if 2*b+c = d then 1 else 0) +
  (if b+2*c = d then 1 else 0) +
  (if b+d = 2*c then 1 else 0)

end Queens.FourMass198
