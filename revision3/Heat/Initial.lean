import Heat.Descent

/-! Uniform seeds and an explicit error budget at scale τ = ⌊γN⌋. -/
noncomputable section
namespace Heat
open Overlaps Real Finset Filter
open Subthree (Setting Scale)
open Overlaps.Cert (Seed Feature allowed colourFeature factor density log_size)
variable {V : Type} [Fintype V] [DecidableEq V] {s : Setting} (P : Plan s)

def Plan.eligible (C : Colour V) (W : Finset V) (t : ℝ) (v : V) :=
  P.p+2*t ≤ density C W true v ∧ (0 < s.u → P.z+2*t ≤ density C W false v)

def Plan.rate (k l : ℕ) := (P.a+P.eNew)*k + (P.bNew+P.c)*l

set_option maxHeartbeats 900000 in
theorem Plan.abundance (P : Plan s) (ha : P.toPlan.Admissible) {t f η : ℝ}
    (ht : 0 < t) (ht' : t ≤ 1) (htz : P.z+2*t ≤ 1) (hf : 0 < f) (hη : 0 < η) :
    ∃ N₀ : ℕ, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V) (W J : Finset V)
    (k l : ℕ) (M : ℝ), N₀ ≤ k+l → W.Nonempty → C.Bad W k l → Control P C W k l M →
    J ⊆ W → (∀ v ∈ J, P.eligible C W t v) → f*W.card ≤ J.card →
    (1+s.w+s.u)*log W.card ≤ (1+s.u)*M + P.rate k l + η*((k:ℝ)+l) - s.w*log f := by
  let q := η/(4*s.w)
  let γ := q/(1+4*|log t|)
  have hw' := s.hw
  have hq : 0 < q := by unfold q; positivity
  have hg : 0 < γ := by unfold γ; positivity
  obtain ⟨N₀,hN⟩ := eventually_atTop.1 (P.toPlan.choose_scale hg hq ha)
  refine ⟨N₀,?_⟩
  intro V ft de C W J k l M hn hw hbad hc hj he hcard
  obtain ⟨K,hd,htau,hsmall⟩ := hN (k+l) hn
  have hlog := log_size hbad hw
  have hbad' : C.Bad W (k+l) (k+l) :=
    ⟨fun X hx hm => (hbad.1 X hx hm).trans_le (Nat.le_add_right _ _),
     fun X hx hm => (hbad.2 X hx hm).trans_le (Nat.le_add_left _ _)⟩
  have hs := hsmall C W hw hbad' (by rw [Nat.cast_add]; exact hlog)
  let x := Subthree.Scale.start W hw t ht ht'
  have h1 : allowed W K.r x := fun _ => Weights.uniform_carried W hw
  have h2 : allowed W K.b x := fun _ => Weights.uniform_carried W hw
  have hub := pooled_upper (P := P) hs hc le_rfl le_rfl (Subset.refl W) (Subset.refl W) hbad hbad h1 h2
  let g := (t*t)^K.n * (t*t)^K.n
  have hg' : 0 < g := by unfold g; positivity
  have hlow : f*g*W.card ≤ K.total C W W x x := by
    rw [mul_right_comm]
    exact (mul_le_mul_of_nonneg_right hcard hg'.le).trans (K.base_total C W hw ht ht' htz J hj he)
  have h := (mul_le_mul_of_nonneg_right hlow (exp_pos (-K.pen x x)).le).trans hub
  have hw'' : 1 ≤ (W.card:ℝ) := by exact_mod_cast card_pos.mpr hw
  have hwpos : 0 < (W.card:ℝ) := zero_lt_one.trans_le hw''
  have hh := Real.log_le_log (by positivity) h
  rw [Real.log_mul (by positivity) (exp_pos _).ne',
      Real.log_mul (by positivity) hwpos.ne',Real.log_mul hf.ne' hg'.ne',
      Real.log_mul (exp_pos _).ne' (exp_pos _).ne', log_exp,log_exp,log_exp] at hh
  have hglog : log g = 4*K.n*log t := by
    unfold g
    rw [log_mul (by positivity) (by positivity),log_pow,log_mul ht.ne' ht.ne']
    ring
  rw [hglog,Nat.cast_add] at hh
  rw [Nat.cast_add] at htau
  have step : γ*(1+4*|log t|) = q := div_mul_cancel₀ _ (by positivity)
  have htlog : -(q*((k:ℝ)+l)) ≤ 4*K.n*log t := by
    have hv := mul_le_mul_of_nonneg_right htau (abs_nonneg (log t))
    have hn' := mul_le_mul_of_nonneg_left (neg_le_abs (log t)) (Nat.cast_nonneg K.n)
    rw [← step]
    linarith only [hv,hn', mul_nonneg hg.le (show 0 ≤ (k:ℝ)+l by positivity)]
  have hδ := mul_le_mul hd hlog (Real.log_nonneg hw'') hq.le
  have hpen : (1+s.u)/s.w*log W.card - 2*K.δ*log W.card ≤ -K.pen x x :=
    K.base_pen W hw t ht ht'
  have hfinal : log f + log W.card + (1+s.u)/s.w*log W.card ≤
      4*q*((k:ℝ)+l) + allowance P M k l k l := by
    linarith only [hh,hpen,hδ,htlog]
  unfold allowance q at hfinal
  field_simp at hfinal
  unfold rate
  linarith only [hfinal]

end Heat
