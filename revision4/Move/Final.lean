import Move.Records
import Move.Close
import Move.Entries

/-! The diagonal bound, with no hypotheses. -/
namespace Move
open Overlaps Filter Real

def caps := entries.map (Entry.caps records)

theorem fits : entries.all (Entry.fits records) = true := by native_decide
theorem priced : Heat.Scalar.prices Heat.Proof.upgraded caps = true := by native_decide

theorem diagonal :
    limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤ exp 1.092101046 ∧
    exp 1.092101046 < 2.9805298 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ramseyNumber n n : ℝ) < (2.9805298:ℝ)^n :=
  Heat.from_upgrades (Heat.Scalar.upgrade priced (settled checked entries fits))

#check diagonal
#print axioms diagonal
end Move
