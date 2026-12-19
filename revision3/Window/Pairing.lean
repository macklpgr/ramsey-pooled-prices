import Window.Factor

/-! Normalized likelihoods relative to a common reference intensity. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M}
  {D H G : M → ℝ}

def density (B : Subthree.Poisson.Window Ω M) (D : M → ℝ) (w : Ω) :=
  exp (sumAt B D w - compensator B D)

def change (B : Subthree.Poisson.Window Ω M) (μ : Measure Ω) (G : M → ℝ) :=
  μ.withDensity fun w => ENNReal.ofReal (density B G w)

def lr (B : Subthree.Poisson.Window Ω M) (G D : M → ℝ) (w : Ω) :=
  density B D w / density B G w

lemma density_pos (B : Subthree.Poisson.Window Ω M) (D : M → ℝ) (w : Ω) :
    0 < density B D w := exp_pos _

lemma density_meas (b : Bdd B D) : Measurable (density B D) :=
  ((B.samples D b.meas).sub measurable_const).exp

lemma lr_meas (bg : Bdd B G) (bd : Bdd B D) : Measurable (lr B G D) :=
  (density_meas bd).div (density_meas bg)

lemma lr_pos (B : Subthree.Poisson.Window Ω M) (G D : M → ℝ) (w : Ω) :
    0 < lr B G D w := div_pos (density_pos ..) (density_pos ..)

variable [IsProbabilityMeasure μ]

lemma mass_density (h : Transform B μ) (bd : Bdd B D) :
    Integrable (density B D) μ ∧ (∫ w, density B D w ∂μ) = 1 := by
  have e : density B D = fun w => exp (sumAt B D w) * exp (-compensator B D) := by
    funext w; rw [density,sub_eq_add_neg,exp_add]
  rw [e]
  refine ⟨(h D bd).1.mul_const _,?_⟩
  rw [integral_mul_const,(h D bd).2,measure_univ,ENNReal.toReal_one,one_mul,← exp_add]
  simp

lemma change_prob (h : Transform B μ) (bg : Bdd B G) :
    IsProbabilityMeasure (change B μ G) := by
  constructor
  rw [change,withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ,
    ← ofReal_integral_eq_lintegral_ofReal (mass_density h bg).1
      (Eventually.of_forall fun w => (density_pos _ _ w).le),(mass_density h bg).2]
  simp

omit [IsProbabilityMeasure μ] in
lemma transfer {X : Ω → ℝ} (bg : Bdd B G) (hm : Measurable X) (hn : ∀ w, 0 ≤ X w)
    {r : ℝ} (hi : Integrable (fun w => density B G w*X w) μ)
    (he : (∫ w, density B G w*X w ∂μ) = r) :
    Integrable X (change B μ G) ∧ (∫ w, X w ∂change B μ G) = r := by
  constructor
  · refine ⟨hm.aestronglyMeasurable,
      (hasFiniteIntegral_iff_ofReal (Eventually.of_forall hn)).mpr ?_⟩
    rw [change,lintegral_withDensity_eq_lintegral_mul μ (density_meas bg).ennreal_ofReal
      hm.ennreal_ofReal]
    have hh := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun w =>
      mul_nonneg (density_pos B G w).le (hn w))).mp hi.hasFiniteIntegral
    simpa only [ENNReal.ofReal_mul (density_pos _ _ _).le,Pi.mul_apply] using hh
  · rw [change,integral_withDensity_eq_integral_toReal_smul
      (density_meas bg).ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    simpa only [ENNReal.toReal_ofReal (density_pos _ _ _).le,smul_eq_mul] using he

lemma lr_mean (h : Transform B μ) (bg : Bdd B G) (bd : Bdd B D) :
    Integrable (lr B G D) (change B μ G) ∧ (∫ w, lr B G D w ∂change B μ G) = 1 := by
  have eq (w : Ω) : density B G w * lr B G D w = density B D w :=
    mul_div_cancel₀ _ (density_pos _ _ _).ne'
  apply transfer bg (lr_meas bg bd) (fun w => (lr_pos _ _ _ w).le)
  · simp_rw [eq]; exact (mass_density h bd).1
  · simp_rw [eq]; exact (mass_density h bd).2

def cov (B : Subthree.Poisson.Window Ω M) (G D H : M → ℝ) :=
  ∫ i, exp (G i) * (exp (D i-G i)-1) * (exp (H i-G i)-1) ∂B.intensity

lemma cov_eq [IsFiniteMeasure B.intensity] (bg : Bdd B G) (bd : Bdd B D) (bh : Bdd B H) :
    cov B G D H = compensator B (fun i => D i+H i-G i) + compensator B G -
      compensator B D - compensator B H := by
  let J := fun i => D i+H i-G i
  have bj : Bdd B J := (bd.add bh).sub bg
  have e (i : M) : exp (G i) * (exp (D i-G i)-1) * (exp (H i-G i)-1) =
      Subthree.Poisson.norm J i + Subthree.Poisson.norm G i -
        Subthree.Poisson.norm D i - Subthree.Poisson.norm H i := by
    unfold Subthree.Poisson.norm J
    rw [exp_sub,exp_sub,exp_sub,exp_add]
    field_simp
    ring
  unfold cov compensator
  simp_rw [e]
  erw [integral_sub ((bj.normed.int.add bg.normed.int).sub bd.normed.int) bh.normed.int,
    integral_sub (bj.normed.int.add bg.normed.int) bd.normed.int,
    integral_add bj.normed.int bg.normed.int]

theorem pairing [IsFiniteMeasure B.intensity] (h : Transform B μ)
    (bg : Bdd B G) (bd : Bdd B D) (bh : Bdd B H) :
    Integrable (fun w => lr B G D w * lr B G H w) (change B μ G) ∧
      (∫ w, lr B G D w * lr B G H w ∂change B μ G) = exp (cov B G D H) := by
  let J := fun i => D i+H i-G i
  have bj : Bdd B J := (bd.add bh).sub bg
  have e (w : Ω) : density B G w * (lr B G D w * lr B G H w) =
      density B J w * exp (cov B G D H) := by
    rw [cov_eq bg bd bh]
    unfold lr density
    rw [← exp_sub,← exp_sub,← exp_add,← exp_add,← exp_add]
    congr 1
    simp only [J,sumAt,Points.total,Finset.sum_sub_distrib,Finset.sum_add_distrib]
    ring
  apply transfer (X := fun w => lr B G D w * lr B G H w) bg ((lr_meas bg bd).mul (lr_meas bg bh))
    (fun w => (mul_pos (lr_pos ..) (lr_pos ..)).le)
  · simp_rw [e]; exact (mass_density h bj).1.mul_const _
  · simp_rw [e]; rw [integral_mul_const,(mass_density h bj).2,one_mul]

#print axioms pairing
end Heat.Window
