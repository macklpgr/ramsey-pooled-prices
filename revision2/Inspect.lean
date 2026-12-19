import Fine.Final

open Overlaps
#print Overlaps.Forces
#print Overlaps.ramseyNumber
#check Subthree.listed_price
#print axioms Subthree.listed_price
#check Fine.Proof.certified
#print axioms Fine.Proof.certified
#check Fine.root_bound
#print axioms Fine.root_bound
#check Fine.Proof.decimal
#print axioms Fine.Proof.decimal
#check Fine.Proof.from_prices
#print axioms Fine.Proof.from_prices
#check Fine.ramsey_2987390
#print axioms Fine.ramsey_2987390

/-- Check the released claim against a fresh type, with no price or graph hypotheses. -/
example :
    Filter.limsup (fun k : ℕ => (ramseyNumber k k : ℝ) ^ (1/(k:ℝ))) Filter.atTop ≤
      Real.exp 1.0944 ∧ Real.exp 1.0944 < 2.987390 ∧
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < (2.987390:ℝ)^k :=
  Fine.ramsey_2987390
