import Heat.Close
import Heat.Pay

namespace Heat
open Overlaps Filter Real

/-- Eventual strict inequality, assuming only the explicit local upgrades. -/
theorem from_upgrades (h : Proof.Upgrades) :
    limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤ exp 1.092101046 ∧
    exp 1.092101046 < 2.9805298 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ramseyNumber n n : ℝ) < (2.9805298:ℝ)^n := by
  have hh := Proof.from_prices (Proof.certified h)
  refine ⟨hh.1,hh.2.1,?_⟩
  exact eventually_atTop.mp (any_base (Proof.criterion (Proof.certified h)) Proof.decimal)

#print axioms Heat.from_upgrades
end Heat
