import Pool.ListedPrice
import Fine.Fill
import Fine.Witness

noncomputable section
namespace Fine.Proof
open Subthree Subthree.Regular Subthree.Numeric Subthree.Marginal
open Real Set
theorem ratesPaid : Tariff.Valid rates := by
  · intro i hi j hj hz
    have ip : 0 < i := by
      by_contra! bad
      have e : i = 0 := by omega
      rw [e,Tariff.raw,show rates 0 = 0 by rfl,slot] at hz
      simp at hz
    by_cases jp : j = 0
    · subst j
      unfold Point.Paid
      change cost _ (scaled 0 100).v ≤ _
      rw [scaled_eq,Nat.cast_zero,zero_div]
      exact at_zero _
    refine Point.paid_of_tests gaussian_balls _ ?_ ?_ (scalar_tests.1 i hi j hj hz)
    · change (scaled i 1000).v ∈ Ioo (0:ℝ) 1
      rw [scaled_eq]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hi)⟩
    · change (scaled j 100).v ∈ Ioo (0:ℝ) 1
      rw [scaled_eq]
      have jp' := Nat.pos_of_ne_zero jp
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hj)⟩

theorem certified : Pay := by
  intro s P a ha ho v hv hv' hi
  rcases ha with ⟨b,hb,hu⟩|⟨r,hr,rfl⟩|⟨t,ht,rfl⟩
  · exact listed_price P ⟨b,hb,_,_,_,hu,ho,v,hv,hv',hi⟩
  · exact FineSolo.admissible r hr P ho hi
  obtain ⟨z,hz,hn⟩ := get_joint newCheck.1 (Tariff.grid_ok Peak.Proof.extended (Peak.Proof.extended_valid ratesPaid) newCheck.2) ht
  by_contra h
  obtain ⟨r⟩ := of_failure h
  obtain ⟨L,hL,hu⟩ := r.has_limit.lift
  exact L.excluded hL (Or.inr (Joint.covers hL.calibration hu scales (b := t)
    ho hv hv' hi hz hn)) checked_fourier

#print axioms Fine.Proof.certified
end Fine.Proof
