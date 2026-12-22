import Queens.Bounds.Rough168.Finish
import Queens.Bounds.Inverse168.Gram
import Queens.Bounds.Real168.Plan
import Queens.Bounds.Links168.Bound

namespace Queens.Join168

theorem build : Rough168.Build := by
  intro b h R hn rate _lo pad rough odd bal allowed axes hm slack
  have gap := Inverse168.margin_of_links bal (Links168.bound odd bal rough rate pad)
  obtain ⟨y,eq,price⟩ := Inverse168.response odd bal (by omega) (by omega) gap
  exact Real168.plan (b:=b) bal allowed axes hm _ slack y eq price

theorem ninth :
    ∃ N : ℕ, ∀ (n : ℕ) (C : Clues), Route100.Legal n C → 9 * C.length ≤ n → N ≤ n →
      ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : ℤ, r ∈ indices n ∧ f r = c :=
  Rough168.complete build

#print axioms build
#print axioms ninth
end Queens.Join168
