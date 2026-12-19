import Window.Final
open Overlaps

#print Overlaps.Forces
#print Overlaps.ramseyNumber
#check Subthree.listed_price
#print axioms Subthree.listed_price
#print axioms Heat.root_bound
#print axioms Heat.Proof.decimal
#print axioms Heat.Proof.from_prices
#print axioms Heat.Proof.certified
#print axioms Heat.Normal.large_rate
#print axioms Heat.Normal.paired_rate
#print axioms Heat.Window.small
#print axioms Heat.Schedule.Budget.sound
#print axioms Heat.Schedule.checkTest_ok
#print axioms Heat.Schedule.close
#print axioms Heat.Schedule.unconditional
#check Heat.Schedule.diagonal
#print axioms Heat.Schedule.diagonal

example :
    Filter.limsup (fun k : ℕ => (ramseyNumber k k : ℝ) ^ (1/(k:ℝ))) Filter.atTop ≤
      Real.exp 1.092746 ∧ Real.exp 1.092746 < 2.982453 ∧
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < (2.982453:ℝ)^k :=
  Heat.Schedule.diagonal
