import Queens.Bounds.Queens

namespace Queens.Route100
abbrev Point := Int × Int
def InRange (n : Nat) (p : Point) := p.1 ∈ indices n ∧ p.2 ∈ indices n
def Sep (p q : Point) := p.1 ≠ q.1 ∧ p.2 ≠ q.2 ∧ p.1+p.2 ≠ q.1+q.2 ∧ p.1-p.2 ≠ q.1-q.2
def Legal (n : Nat) (Q : Clues) := (∀ p ∈ Q, InRange n p) ∧ Q.Pairwise Sep
def col (N x : Int) := if 3*x < N then 3*x else if 3*x < 2*N then 3*x-N else 3*x-2*N
def base (N x : Int) : Point := (x,col N x)
def From (N : Nat) (O : Clues) := ∀ p ∈ O, p = base N p.1
def Free (r c : Int) (Q : Clues) := ∀ q ∈ Q, r ≠ q.1 ∧ c ≠ q.2
theorem flip {p q : Point} (h : Sep p q) : Sep q p :=
  ⟨Ne.symm h.1,Ne.symm h.2.1,Ne.symm h.2.2.1,Ne.symm h.2.2.2⟩
end Queens.Route100
