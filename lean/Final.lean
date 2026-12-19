import Pool.Close
import Pool.ListedPrice

namespace Pool
open Overlaps Filter Real

theorem pooled_ramsey :
    limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤ exp 1.095438500282 ∧
    exp 1.095438500282 < 2.99049372826875 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ramseyNumber n n : ℝ) < (2.9905:ℝ)^n :=
  Proof.from_prices Subthree.listed_price

#print axioms Pool.pooled_ramsey
end Pool
