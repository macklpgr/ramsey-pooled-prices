import Subthree.Direct
import Mathlib.Probability.Moments.MGFAnalytic
import Mathlib.Probability.Moments.ComplexMGF

/-! Signed Laplace functionals on a bounded window. Only the nonnegative
factorial tests are used. All analytic continuation is in one real variable. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M} {a : Model Ω M}
  {D H G : M → ℝ}

def sumAt (B : Subthree.Poisson.Window Ω M) (D : M → ℝ) (w : Ω) :=
  (B.points w).total D

def tilt (μ : Measure Ω) (X : Ω → ℝ) :=
  μ.withDensity fun w => ENNReal.ofReal (exp (X w))

lemma tilt_mgf {X Y : Ω → ℝ} (hx : Measurable X) (t : ℝ) :
    mgf Y (tilt μ X) t = ∫ w, exp (X w + t*Y w) ∂μ := by
  unfold mgf tilt
  rw [integral_withDensity_eq_integral_toReal_smul hx.exp.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (exp_pos _).le,smul_eq_mul,exp_add]

lemma tilt_int {X Y : Ω → ℝ} (hx : Measurable X) (hy : Measurable Y)
    {t : ℝ} (hi : Integrable (fun w => exp (X w+t*Y w)) μ) :
    t ∈ integrableExpSet Y (tilt μ X) := by
  refine ⟨(measurable_const.mul hy).exp.aestronglyMeasurable,
    (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ => (exp_pos _).le)).mpr ?_⟩
  rw [tilt,lintegral_withDensity_eq_lintegral_mul μ (g := fun w => ENNReal.ofReal (exp (t*Y w))) hx.exp.ennreal_ofReal
    (measurable_const.mul hy).exp.ennreal_ofReal]
  have h := (hasFiniteIntegral_iff_ofReal (Eventually.of_forall fun _ =>
    (exp_pos _).le)).mp hi.hasFiniteIntegral
  simpa only [exp_add,ENNReal.ofReal_mul (exp_pos _).le,Pi.mul_apply] using h

lemma entire {X : Ω → ℝ} (h : ∀ t, t ∈ integrableExpSet X μ) :
    AnalyticOnNhd ℝ (mgf X μ) Set.univ := by
  have e : integrableExpSet X μ = Set.univ := Set.eq_univ_of_forall h
  simpa only [e,interior_univ] using (analyticOnNhd_mgf (X := X) (μ := μ))

def Formula (B : Subthree.Poisson.Window Ω M) (μ : Measure Ω) (D : M → ℝ) :=
  Integrable (fun w => exp (sumAt B D w)) μ ∧
    (∫ w, exp (sumAt B D w) ∂μ) = (μ Set.univ).toReal * exp (compensator B D)

lemma positive [IsFiniteMeasure B.intensity] {F : Plane × ℝ → ℝ≥0∞}
    (hb : Background B a μ) (hf : Measurable F)
    [IsFiniteMeasure (μ.withDensity (F ∘ rest B a))]
    (bd : Bdd B D) (hn : ∀ x, 0 ≤ D x) :
    Formula B (μ.withDensity (F ∘ rest B a)) D := by
  let ν := μ.withDensity (F ∘ rest B a)
  have hm : Measurable (fun w => exp (sumAt B D w)) := (B.samples D bd.meas).exp
  have h : (∫⁻ w, ENNReal.ofReal (exp (sumAt B D w)) ∂ν) =
      ν Set.univ * ENNReal.ofReal (exp (compensator B D)) := by
    unfold ν
    rw [lintegral_withDensity_eq_lintegral_mul μ (hf.comp (rest_meas B a)) hm.ennreal_ofReal,
      withDensity_apply _ MeasurableSet.univ,Measure.restrict_univ]
    have he := hb.grow hf (f := Subthree.Poisson.norm D)
      (bd.meas.exp.sub measurable_const)
      (fun x => sub_nonneg.mpr (one_le_exp_iff.mpr (hn x))) bd.normed.int
    unfold Subthree.Poisson.norm at he
    simp_rw [Points.grow_exp] at he
    exact he
  have hp : 0 ≤ᵐ[ν] fun w => exp (sumAt B D w) :=
    Eventually.of_forall fun _ => (exp_pos _).le
  constructor
  · refine ⟨hm.aestronglyMeasurable,(hasFiniteIntegral_iff_ofReal hp).mpr ?_⟩
    rw [h]
    exact ENNReal.mul_lt_top (measure_lt_top _ _) ENNReal.ofReal_lt_top
  · rw [integral_eq_lintegral_of_nonneg_ae hp hm.aestronglyMeasurable,h,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (exp_pos _).le]

lemma signed [IsFiniteMeasure B.intensity] [IsFiniteMeasure μ]
    (h : ∀ D, Bdd B D → (∀ i, 0 ≤ D i) → Formula B μ D)
    (bh : Bdd B H) (bg : Bdd B G) (hn : ∀ i, 0 ≤ H i) (gn : ∀ i, 0 ≤ G i) :
    Formula B μ (fun x => H x - G x) := by
  let D (t : ℝ) (x : M) := H x + t * G x
  have bd (t) : Bdd B (D t) := bh.add (bg.scale t)
  have sm (t) (w) : sumAt B (D t) w = sumAt B H w + t*sumAt B G w := by
    simp only [sumAt,Points.total,D,Finset.sum_add_distrib,Finset.mul_sum]
  have hi (t) : Integrable (fun w => exp (sumAt B (D t) w)) μ := by
    have hp := (h (D |t|) (bd _) fun x =>
      add_nonneg (hn x) (mul_nonneg (abs_nonneg _) (gn x))).1
    refine hp.mono_nonneg (B.samples _ (bd t).meas).exp.aestronglyMeasurable
      (Eventually.of_forall fun _ => (exp_pos _).le) (Eventually.of_forall fun w => ?_)
    simp only [sm,exp_le_exp]
    exact add_le_add (le_refl _) (mul_le_mul_of_nonneg_right (le_abs_self t)
      (by unfold sumAt Points.total; exact Finset.sum_nonneg fun _ _ => gn _))
  have hl : AnalyticOnNhd ℝ (mgf (sumAt B G) (tilt μ (sumAt B H))) Set.univ := by
    apply entire
    intro t
    apply tilt_int (X := sumAt B H) (Y := sumAt B G) (B.samples _ bh.meas) (B.samples _ bg.meas)
    simpa only [sm] using hi t
  have hr : AnalyticOnNhd ℝ (mgf G (tilt B.intensity H)) Set.univ :=
    entire fun t => tilt_int bh.meas bg.meas (bd t).ex.int
  let c := ∫ _ : M, (1:ℝ) ∂B.intensity
  have eqL (t) : mgf (sumAt B G) (tilt μ (sumAt B H)) t =
      ∫ w, exp (sumAt B (D t) w) ∂μ := by
    rw [tilt_mgf (X := sumAt B H) (B.samples _ bh.meas)]
    simp only [sm]
  have eqR (t) : mgf G (tilt B.intensity H) t - c = compensator B (D t) := by
    rw [tilt_mgf bh.meas]
    exact (integral_sub (bd t).ex.int (integrable_const (1:ℝ))).symm
  have ha : AnalyticOnNhd ℝ (fun t => (μ Set.univ).toReal *
      exp (mgf G (tilt B.intensity H) t - c)) Set.univ :=
    by
      intro t ht
      exact analyticAt_const.mul (analyticAt_rexp.comp ((hr t ht).sub analyticAt_const))
  have he := hl.eqOn_of_preconnected_of_eventuallyEq ha isPreconnected_univ
    (Set.mem_univ (1:ℝ)) (by
      filter_upwards [lt_mem_nhds zero_lt_one] with t ht
      rw [eqL,eqR]
      exact (h (D t) (bd t) fun i => add_nonneg (hn i) (mul_nonneg ht.le (gn i))).2)
  have eh := he (Set.mem_univ (-1:ℝ))
  dsimp only at eh
  rw [eqL,eqR] at eh
  have hd : D (-1) = fun x => H x - G x := by funext x; simp [D,sub_eq_add_neg]
  rw [← hd]
  exact ⟨hi _,eh⟩

#print axioms signed
end Heat.Window
