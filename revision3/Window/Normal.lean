import Window.Test
import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! Only a short interval of the standard normal distribution is used. -/
noncomputable section
namespace Heat.Normal
open MeasureTheory ProbabilityTheory Real Set
open scoped ENNReal

abbrev law := gaussianReal 0 1
def Φ (x : ℝ) := law.real (Iic x)

lemma symm (x : ℝ) : Φ (-x) = 1-Φ x := by
  have : NullSingletonClass law := nullSingletonClass_gaussianReal one_ne_zero
  have eq : law.map (fun y => -y) = law := by
    simpa [law] using (gaussianReal_map_neg (μ := 0) (v := 1))
  have he : law (Iic (-x)) = law (Ici x) := by
    calc
      _ = law.map (fun y => -y) (Iic (-x)) := by rw [eq]
      _ = _ := by
        rw [Measure.map_apply measurable_neg measurableSet_Iic]
        congr 1; ext y; simp
  have hi : law (Ici x) = law (Ioi x) := measure_congr Ioi_ae_eq_Ici.symm
  unfold Φ
  rw [← probReal_univ (μ := law),← measureReal_compl measurableSet_Iic,compl_Iic]
  exact congrArg ENNReal.toReal (he.trans hi)

lemma diff {x y : ℝ} (h : x ≤ y) :
    Φ y-Φ x = ∫ z in Ioc x y, gaussianPDFReal 0 1 z := by
  unfold Φ
  rw [← measureReal_sdiff (Iic_subset_Iic.mpr h) measurableSet_Iic,Iic_sdiff_Iic,
    Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero]
  exact ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg 0 1))

lemma coeff : 0.3988 ≤ (√(2*π))⁻¹ ∧ (√(2*π))⁻¹ ≤ 0.3991 := by
  have h := Real.sq_sqrt (by positivity : 0 ≤ 2*π)
  have hp : 0 < √(2*π) := by positivity
  rw [inv_eq_one_div,le_div_iff₀ hp,div_le_iff₀ hp]
  constructor
  · nlinarith [pi_lt_d4]
  · nlinarith [pi_gt_d2]

lemma density_bounds {x : ℝ} (hl : -0.5 ≤ x) (hu : x ≤ 0.5) :
    0.351 ≤ gaussianPDFReal 0 1 x ∧
    0.3988*(1-0.5*x^2) ≤ gaussianPDFReal 0 1 x ∧
    gaussianPDFReal 0 1 x ≤ 0.3991*(1-0.46875*x^2) := by
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero]
  have hh : x^2 ≤ 0.25 := by nlinarith
  have ht := Real.exp_bound' (by norm_num : (0:ℝ) ≤ 0.125) (by norm_num)
    (n := 3) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at ht
  have hg := Real.sum_le_exp_of_nonneg (x := x^2/2) (by positivity) 3
  norm_num [Finset.sum_range_succ,Nat.factorial] at hg
  have he : exp (-(x^2)/2) ≤ 1-0.46875*x^2 := by
    rw [neg_div,Real.exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
    have ha : 1+x^2/2+x^4/8 ≤ exp (x^2/2) := by linarith
    nlinarith only [mul_le_mul_of_nonneg_left ha (by linarith : 0 ≤ 1-0.46875*x^2),
      mul_le_mul_of_nonneg_right hh (sq_nonneg (x^2)),
      mul_le_mul_of_nonneg_right hh (sq_nonneg x),sq_nonneg x]
  refine ⟨?_,?_,mul_le_mul coeff.2 he (exp_pos _).le (by norm_num)⟩
  · apply le_trans _ (mul_le_mul coeff.1
      (exp_le_exp.mpr (by linarith : -0.125 ≤ -(x^2)/2)) (exp_pos _).le (by positivity))
    rw [exp_neg,← div_eq_mul_inv,le_div_iff₀ (exp_pos _)]
    linarith
  · exact mul_le_mul coeff.1 (by linarith [add_one_le_exp (-(x^2)/2)])
      (by linarith) (by positivity)

lemma poly (a b : ℝ) :
    (∫ x in Ioc (0:ℝ) 0.5, a*(1-b*x^2)) = a*(0.5-b/24) := by
  rw [← intervalIntegral.integral_of_le (by norm_num : (0:ℝ)≤0.5),
    intervalIntegral.integral_const_mul,intervalIntegral.integral_sub
      (by exact intervalIntegrable_const) (by exact (by fun_prop : Continuous
        (fun x : ℝ => b*x^2)).intervalIntegrable _ _),
    intervalIntegral.integral_const,intervalIntegral.integral_const_mul,integral_pow]
  norm_num
  ring_nf; simp

theorem tail : 0.308 ≤ 1-Φ 0.5 ∧ 1-Φ 0.5 ≤ 0.31 := by
  have hz := symm 0
  rw [neg_zero] at hz
  have hi (a b : ℝ) : IntegrableOn (fun x => a*(1-b*x^2)) (Ioc (0:ℝ) 0.5) :=
    (by fun_prop : Continuous (fun x : ℝ => a*(1-b*x^2))).integrableOn_Icc.mono_set Ioc_subset_Icc_self
  have hl := setIntegral_mono_on (hi 0.3988 0.5)
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc
    fun x hx => (density_bounds (by linarith [hx.1]) hx.2).2.1
  have hu := setIntegral_mono_on (integrable_gaussianPDFReal 0 1).integrableOn
    (hi 0.3991 0.46875) measurableSet_Ioc
    fun x hx => (density_bounds (by linarith [hx.1]) hx.2).2.2
  rw [poly,← diff (by norm_num)] at hl hu
  constructor <;> linarith

theorem shift {t : ℝ} (ht : 0 ≤ t) (ht' : t ≤ 1) :
    0.351*t ≤ Φ 0.5-Φ (0.5-t) ∧ Φ 0.5-Φ (0.5-t) ≤ Φ 0.5 := by
  refine ⟨?_,sub_le_self _ measureReal_nonneg⟩
  rw [diff (by linarith)]
  have hl := setIntegral_mono_on (s := Ioc (0.5-t) 0.5)
    (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top) : IntegrableOn (fun _ => (0.351:ℝ)) _ volume)
    (integrable_gaussianPDFReal 0 1).integrableOn measurableSet_Ioc
    fun x hx => (density_bounds (by linarith [hx.1]) hx.2).1
  rw [setIntegral_const,volume_real_Ioc,smul_eq_mul,max_eq_left (by linarith)] at hl
  linarith

#print axioms tail
#print axioms shift
end Heat.Normal
