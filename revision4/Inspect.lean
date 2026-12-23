import Move.Final
open Overlaps

#print Overlaps.Forces
#print Overlaps.ramseyNumber
#check Move.Excluded.carry
#print axioms Subthree.listed_price
#print axioms Move.cost_shrink
#print axioms Move.J_shrink
#print axioms Move.Excluded.carry
#print axioms Move.carries_ok
#print axioms Heat.Scalar.upgrade
#print axioms Heat.Schedule.checkTest_ok
#print axioms Heat.root_bound
#print axioms Heat.Proof.decimal
#print axioms Heat.Proof.certified
#print axioms Heat.Proof.from_prices
#print axioms Move.Base.sound
#print axioms Move.checked
#print axioms Move.settled
#check Move.diagonal
#print axioms Move.diagonal

/-- The claim restated against a fresh type. -/
example :
    Filter.limsup (fun k : ℕ => (ramseyNumber k k : ℝ) ^ (1/(k:ℝ))) Filter.atTop ≤
      Real.exp 1.092101046 ∧ Real.exp 1.092101046 < 2.9805298 ∧
    ∃ N : ℕ, ∀ k : ℕ, N ≤ k → (ramseyNumber k k : ℝ) < (2.9805298:ℝ)^k :=
  Move.diagonal

/-- The integer form, with the least order written out. -/
example : ∃ N : ℕ, ∀ k : ℕ, N ≤ k → ∃ r : ℕ,
    IsLeast {m : ℕ | ∀ G : SimpleGraph (Fin m),
      (∃ X, G.IsNClique k X) ∨ (∃ X, G.IsNIndepSet k X)} r ∧ (r:ℝ) < (2.9805298:ℝ)^k := by
  obtain ⟨N,h⟩ := Move.diagonal.2.2
  exact ⟨N,fun k hk => ⟨ramseyNumber k k,
    ⟨ramsey_forces k k,fun _ hf => ramsey_le hf⟩,h k hk⟩⟩
