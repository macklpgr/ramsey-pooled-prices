import Pool.ListedPrice
import Heat.Fill


noncomputable section
namespace Heat.Proof
open Subthree Subthree.Regular Subthree.Numeric Subthree.Marginal
open Real Set
def Upgrades := ∀ {s : Setting} (P : Subthree.Plan s) (t : Grid.Span), t ∈ upgraded →
    Grid.Linked t.o s → ∀ v : ℝ, 0 ≤ v → v ≤ 1 → Grid.Interpolates P t.lo t.hi v → P.Admissible

theorem certified (analytic : Upgrades) : Pay := by
  intro s P a ha ho v hv hv' hi
  rcases ha with ⟨b,hb,hu⟩|⟨r,hr,rfl⟩|⟨t,ht,rfl⟩
  · exact listed_price P ⟨b,hb,_,_,_,hu,ho,v,hv,hv',hi⟩
  · exact FineSolo.admissible r hr P ho hi
  rcases List.mem_append.mp ht with ht|ht
  · exact analytic P t ht ho v hv hv' hi
  · simp [ordinary] at ht

#print axioms Heat.Proof.certified
end Heat.Proof
