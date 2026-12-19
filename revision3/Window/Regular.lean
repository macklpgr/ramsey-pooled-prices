import Window.HeatLaw

/-! Apply the original Fourier row after adding variance only to its first
marginal. Positive weights suffice, even for spectra with a pole at one. -/
noncomputable section
namespace Heat.Normal
open MeasureTheory ProbabilityTheory Real Set Heat.Split Subthree.Marginal Subthree.Compare
open scoped ENNReal

def A (r : PairRow) (z : Plane) := exp (z.1+r.t*z.2-r.z/2)
def C (r : PairRow) (z : Plane) := exp (r.s*z.1+z.2+r.z/2)
def pay (r : PairRow) (x y : ℝ) (z : Plane) :=
  ENNReal.ofReal (min (x*A r z) (y*C r z))
def costs (r : PairRow) (μ : Measure Plane) : Set Plane :=
  {p | 0 ≤ p.1 ∧ 0 ≤ p.2 ∧ ∀ x y : ℝ, 0 < x → 0 < y →
    (∫⁻ z, pay r x y z ∂μ) ≤ ENNReal.ofReal (x*p.1+y*p.2)}

variable {r : PairRow} {μ : Measure Plane} {x y : ℝ}

lemma contact (hx : 0 < x) (hy : 0 < y)
    (hf : (∫⁻ z, pay r x y z ∂μ) ≠ ∞) :
    ∃ a ∈ costs r μ, (∫⁻ z, pay r x y z ∂μ) = ENNReal.ofReal (x*a.1+y*a.2) := by
  let E := {z | x*A r z ≤ y*C r z}
  have hm : MeasurableSet E := by unfold E A C; apply measurableSet_le <;> fun_prop
  let p := ∫⁻ z in E, ENNReal.ofReal (A r z) ∂μ
  let q := ∫⁻ z in Eᶜ, ENNReal.ofReal (C r z) ∂μ
  have eq : (∫⁻ z, pay r x y z ∂μ) = ENNReal.ofReal x*p+ENNReal.ofReal y*q := by
    unfold p q
    rw [← lintegral_add_compl _ hm,
      ← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top,
      ← lintegral_const_mul' (ENNReal.ofReal y) _ ENNReal.ofReal_ne_top]
    congr 1
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm] with z hz
      exact (congrArg ENNReal.ofReal (min_eq_left (show x*A r z ≤ y*C r z from hz))).trans
        (ENNReal.ofReal_mul hx.le)
    · apply lintegral_congr_ae
      filter_upwards [ae_restrict_mem hm.compl] with z hz
      exact (congrArg ENNReal.ofReal (min_eq_right (not_le.mp
        (show ¬x*A r z ≤ y*C r z from hz)).le)).trans (ENNReal.ofReal_mul hy.le)
  rw [eq,ENNReal.add_ne_top] at hf
  have hp : p ≠ ∞ := fun he => hf.1 (ENNReal.mul_eq_top.mpr
    (Or.inl ⟨(ENNReal.ofReal_pos.mpr hx).ne',he⟩))
  have hq : q ≠ ∞ := fun he => hf.2 (ENNReal.mul_eq_top.mpr
    (Or.inl ⟨(ENNReal.ofReal_pos.mpr hy).ne',he⟩))
  have conv (a b : ℝ) (ha : 0 < a) (hb : 0 < b) :
      ENNReal.ofReal (a*p.toReal+b*q.toReal) = ENNReal.ofReal a*p+ENNReal.ofReal b*q := by
    rw [ENNReal.ofReal_add (by positivity) (by positivity),ENNReal.ofReal_mul ha.le,
      ENNReal.ofReal_mul hb.le,ENNReal.ofReal_toReal hp,ENNReal.ofReal_toReal hq]
  refine ⟨(p.toReal,q.toReal),⟨ENNReal.toReal_nonneg,ENNReal.toReal_nonneg,?_⟩,
    eq.trans (conv x y hx hy).symm⟩
  intro a b ha hb
  rw [conv a b ha hb,← lintegral_add_compl _ hm]
  apply add_le_add
  · unfold p
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun z => (ENNReal.ofReal_mono (min_le_left _ _)).trans_eq
      (ENNReal.ofReal_mul ha.le)
  · unfold q
    rw [← lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
    exact lintegral_mono fun z => (ENNReal.ofReal_mono (min_le_right _ _)).trans_eq
      (ENNReal.ofReal_mul hb.le)

lemma proper (h : ENNReal.ofReal r.bound ≤ ∫⁻ z, r.score z ∂μ) :
    Proper (costs r μ) r.bound := by
  rintro a ⟨ha,hb,hc⟩
  refine ⟨ha,hb,(ENNReal.ofReal_le_ofReal_iff (add_nonneg ha hb)).mp (h.trans ?_)⟩
  simpa [pay,A,C,PairRow.score] using hc 1 1 one_pos one_pos

lemma scaled (t w : ℝ) (z : Plane) :
    r.score (z.1+t*w,z.2) = pay r (weight t w) (weight (r.s*t) w) z := by
  unfold PairRow.score pay weight A C
  rw [← exp_add,← exp_add]
  congr 3 <;> ring

variable {ν ξ : Measure ℝ} [IsProbabilityMeasure ν] [IsProbabilityMeasure ξ]

lemma regroup (t : ℝ) :
    (∫⁻ z, r.score z ∂(heated ν t).prod ξ) =
      ∫⁻ w, ∫⁻ z, pay r (weight t w) (weight (r.s*t) w) z ∂ν.prod ξ ∂law := by
  let f (x : ℝ) := ∫⁻ y, r.score (x,y) ∂ξ
  have hf : Measurable f := Measurable.lintegral_prod_right r.measurable
  rw [lintegral_prod _ r.measurable.aemeasurable]
  change (∫⁻ x, f x ∂(ν.prod law).map (addNoise t)) = _
  rw [lintegral_map hf (addNoise_meas t)]
  erw [lintegral_prod_symm _ (hf.comp (addNoise_meas t)).aemeasurable]
  apply lintegral_congr
  intro w
  have hp : Measurable (pay r (weight t w) (weight (r.s*t) w)) := by
    unfold pay A C; fun_prop
  rw [lintegral_prod _ hp.aemeasurable]
  apply lintegral_congr
  intro x
  exact lintegral_congr fun y => scaled t w (x,y)

lemma hot (h : ∀ t : ℝ, 0 < t → t ≤ 0.316 →
    ENNReal.ofReal r.bound ≤ ∫⁻ z, r.score z ∂(heated ν t).prod ξ) :
    Hot (costs r (ν.prod ξ)) r.bound r.s := by
  rintro t ht hu a ⟨ha,ha',ea⟩ b ⟨hb,hb',eb⟩ c
  have hn (w : ℝ) : 0 ≤ pick r.s t c a b w := by
    unfold pick bill weight
    split <;> positivity
  apply (ENNReal.ofReal_le_ofReal_iff (integral_nonneg hn)).mp
  rw [ofReal_integral_eq_lintegral_ofReal (pick_int _ _ _ _ _) (Filter.Eventually.of_forall hn)]
  have he := h t ht hu
  rw [regroup] at he
  apply he.trans
  apply lintegral_mono
  intro w
  simp only [pick]
  split
  · exact eb _ _ (exp_pos _) (exp_pos _)
  · exact ea _ _ (exp_pos _) (exp_pos _)

structure Inputs (r : PairRow) (ν ξ : Measure ℝ) where
  valid : r.Valid
  wide : Spectrum ν
  narrow : Spectrum ξ
  lo : r.band.L ≤ V ν
  hi : V ν ≤ 4.59
  nlo : r.band.L ≤ V ξ
  nhi : V ξ ≤ r.band.U
  unit : ∀ i, wide.c i ≤ 1
  cap : ∀ i, narrow.c i ≤ r.band.cap

lemma ready (d : Inputs r ν ξ) :
    Proper (costs r (ν.prod ξ)) r.bound ∧ Hot (costs r (ν.prod ξ)) r.bound r.s := by
  refine ⟨proper (d.valid ν ξ d.wide d.narrow d.lo (by linarith [d.hi]) d.nlo d.nhi
    d.unit d.cap).le,hot ?_⟩
  intro t ht hu
  apply (d.valid _ _ (extend d.wide d.unit t) d.narrow _ _ d.nlo d.nhi d.unit d.cap).le
  · rw [(variance d.wide t).2]; exact d.lo.trans (le_add_of_nonneg_right (sq_nonneg t))
  · rw [(variance d.wide t).2]; nlinarith [d.hi]

#print axioms ready
#print axioms contact
end Heat.Normal
