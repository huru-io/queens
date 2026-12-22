import Queens

open Queens

example : validPlacement [] = true := by decide
example : validPlacement [0] = true := by decide
example : validPlacement [1, 3, 0, 2] = true := fourQueens
example : validPlacement [0, 1] = false := by decide
example : validPlacement [1, 0] = false := by decide
example : validPlacement [0, 0] = false := by decide
example : validPlacement [1] = false := by decide

#check Queens.Headline.lower
#check Queens.Headline.upper
#check Queens.Headline.bounds
example (n : Nat) : Queens.Route100.Legal n [] := by simp [Queens.Route100.Legal]

-- Check the inclusive and strict rounding conventions independently.
example : 100000 * 10168 ≤ 10168 * 100000 := by decide
example : ¬ 100000 * 10169 ≤ 10168 * 100000 := by decide
example : 1000000 * 211965 < 211966 * 1000000 := by decide
example : ¬ 1000000 * 211966 < 211966 * 1000000 := by decide

#check Queens.Joint206.ordinary
#check Queens.Joint206.board
#check Queens.Joint206.permutation
#check Queens.Joint206.lower_limit
#check Queens.Join168.above_ninth
#check Queens.Audit168.below_ninth

example : ∃ N : Nat, ∀ (n : Nat) (C : Clues), Route100.Legal n C →
    10000000 * C.length ≤ 1123095 * n → N ≤ n →
    ∃ f, Completes n C f ∧ ∀ c ∈ indices n, ∃! r : Int, r ∈ indices n ∧ f r = c :=
  Queens.Joint206.ordinary
