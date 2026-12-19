import Subthree.RunLimitRepresented
import Subthree.RecordBridge
import Subthree.ScalarBridge
import Subthree.RunDeletionProof
import Subthree.FullRows

/- Extraction target for wamlat/swarm-math f1ae579.
   The original profile and both original support fields stay in P.
   The new certificate appears only AFTER this lemma. -/
namespace Subthree
open Regular Numeric Marginal

theorem listed_price {s : Setting} (P : Plan s) (hp : Listed P) :
    P.Admissible := by
  by_contra h
  obtain ⟨r⟩ := of_failure h
  obtain ⟨L, hL, hu⟩ := r.has_limit.lift
  exact L.excluded hL (covered_of_fees hp hL.calibration hu scales regular_fees)
    checked_fourier

#print axioms Subthree.listed_price
end Subthree
