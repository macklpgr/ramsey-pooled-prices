import Fine.Close
import Fine.Pay

namespace Fine
open Overlaps Filter Real

/-- Eventual strict inequality, with no hypothesis on local prices. -/
theorem ramsey_2987390 :
    limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤ exp 1.0944 ∧
    exp 1.0944 < 2.987390 ∧
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ramseyNumber n n : ℝ) < (2.987390:ℝ)^n := by
  have hh := Proof.from_prices Proof.certified
  refine ⟨hh.1,hh.2.1,?_⟩
  exact eventually_atTop.mp (any_base (Proof.criterion Proof.certified) Proof.decimal)

theorem ramsey_2988765 : ∃ N : ℕ, ∀ n : ℕ, N ≤ n →
    (ramseyNumber n n : ℝ) < (2.988765:ℝ)^n := by
  obtain ⟨N,hN⟩ := ramsey_2987390.2.2
  exact ⟨N,fun n hn => (hN n hn).trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num) n)⟩

#print axioms Fine.ramsey_2987390
#print axioms Fine.ramsey_2988765
end Fine
