import Window.Records

namespace Heat.Schedule
open Overlaps Filter Real

theorem verified : verify Proof.upgraded Scalar.inputs records = true := by
  native_decide

theorem unconditional : Scalar.gaps Proof.upgraded Scalar.inputs :=
  close verified

theorem diagonal :
    limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤ exp 1.092746 ∧
    exp 1.092746 < 2.982453 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ramseyNumber n n : ℝ) < (2.982453:ℝ)^n :=
  Scalar.from_scalar unconditional

#check diagonal
#print axioms unconditional
#print axioms diagonal
end Heat.Schedule
