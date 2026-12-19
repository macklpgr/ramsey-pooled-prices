import Window.Cut
import Subthree.FourierRows

/-! Gaussian convolution preserves the quadratic scales. -/
noncomputable section
namespace Heat.Normal
open MeasureTheory ProbabilityTheory Real Set Subthree.Marginal Subthree.Compare
open scoped ENNReal

def addNoise (t : ℝ) (z : ℝ × ℝ) := z.1+t*z.2
lemma addNoise_meas (t : ℝ) : Measurable (addNoise t) := by unfold addNoise; fun_prop
def heated (ν : Measure ℝ) (t : ℝ) := (ν.prod law).map (addNoise t)

variable {ν : Measure ℝ} [IsProbabilityMeasure ν]

instance (t : ℝ) : IsProbabilityMeasure (heated ν t) := mapped (addNoise_meas t)
lemma mem : MemLp (fun x : ℝ => x) 2 law := by
  change MemLp id 2 law
  simpa [law,id_def] using (memLp_id_gaussianReal (μ := 0) (v := 1) 2)

lemma one : (∫ x, x^2 ∂law) = 1 := by
  rw [← variance_of_integral_eq_zero measurable_id'.aemeasurable integral_id_gaussianReal,
    variance_fun_id_gaussianReal,NNReal.coe_one]

lemma mean (d : Spectrum ν) (t : ℝ) :
    Integrable (fun x => x) (heated ν t) ∧ (∫ x, x ∂heated ν t) = 0 := by
  have hi : Integrable (fun x : ℝ => x) law := mem.integrable (by norm_num)
  unfold heated
  rw [integrable_map_measure measurable_id'.aestronglyMeasurable (addNoise_meas t).aemeasurable,
    integral_map (addNoise_meas t).aemeasurable measurable_id'.aestronglyMeasurable]
  refine ⟨(d.int.comp_fst law).add ((hi.comp_snd ν).const_mul t),?_⟩
  unfold addNoise
  rw [integral_add (d.int.comp_fst law) ((hi.comp_snd ν).const_mul t),integral_const_mul,
    integral_fun_fst (fun x : ℝ => x),integral_fun_snd (fun x : ℝ => x),d.zero,integral_id_gaussianReal]
  simp

lemma variance (d : Spectrum ν) (t : ℝ) :
    Integrable (fun x => x^2) (heated ν t) ∧ V (heated ν t) = V ν + t^2 := by
  have hi : Integrable (fun x : ℝ => x) law := mem.integrable (by norm_num)
  have he : (fun z => addNoise t z ^2) = fun z : Plane =>
      z.1^2 + (2*t)*(z.1*z.2) + t^2*z.2^2 := by funext z; unfold addNoise; ring
  have hm : Measurable (fun x : ℝ => x^2) := by fun_prop
  unfold V heated
  rw [integrable_map_measure hm.aestronglyMeasurable (addNoise_meas t).aemeasurable,
    integral_map (addNoise_meas t).aemeasurable hm.aestronglyMeasurable]
  have i1 := d.sq.comp_fst law
  have i2 := (d.int.mul_prod hi).const_mul (2*t)
  have i3 := (mem.integrable_sq.comp_snd ν).const_mul (t^2)
  simp only [Function.comp_def,he]
  refine ⟨(i1.add i2).add i3,?_⟩
  erw [integral_add (i1.add i2) i3,integral_add i1 i2,integral_const_mul,integral_const_mul,
    integral_prod_mul (fun x : ℝ => x) (fun x : ℝ => x),
    integral_fun_fst (fun x : ℝ => x^2),integral_fun_snd (fun x : ℝ => x^2),d.zero,one]
  simp

omit [IsProbabilityMeasure ν] in
lemma transform (t x : ℝ) :
    (∫⁻ y, ENNReal.ofReal (exp (x*y)) ∂heated ν t) =
    (∫⁻ y, ENNReal.ofReal (exp (x*y)) ∂ν) * ENNReal.ofReal (exp ((x*t)^2/2)) := by
  have hm (u : ℝ) : Measurable (fun z => ENNReal.ofReal (exp (u*z))) := by fun_prop
  have hx (z : Plane) : exp (x*addNoise t z) = exp (x*z.1)*exp (x*t*z.2) := by
    rw [← exp_add,addNoise]; congr 1; ring
  rw [heated,lintegral_map (hm x) (addNoise_meas t)]
  simp_rw [hx,ENNReal.ofReal_mul (exp_pos _).le]
  rw [lintegral_prod_mul (hm x).aemeasurable (hm (x*t)).aemeasurable]
  congr 1
  exact (ofReal_integral_eq_lintegral_ofReal (wt (x*t))
    (Filter.Eventually.of_forall fun w => (exp_pos _).le)).symm.trans
    (congrArg ENNReal.ofReal (total (x*t)))

def extend (d : Spectrum ν) (hc : ∀ i, d.c i ≤ 1) (t : ℝ) : Spectrum (heated ν t) where
  g := d.g+t^2
  c := d.c
  hg := add_nonneg d.hg (sq_nonneg _)
  hc := d.hc
  int := (mean d t).1
  zero := (mean d t).2
  sq := (variance d t).1
  total := by rw [(variance d t).2,add_sub_add_right_eq_sub]; exact d.total
  transform := by
    intro x hx he
    obtain ⟨z,hz,hh⟩ := d.transform x hx he
    refine ⟨z,hz,?_⟩
    rw [transform,hh,← ENNReal.ofReal_mul (exp_pos _).le,← exp_add]
    congr 2
    ring
  pole := by
    intro x hx hx' i hi
    exact (hi.not_ge ((mul_le_mul_of_nonneg_right (hc i) hx.le).trans
      (by simpa using hx'.le))).elim

#print axioms extend
end Heat.Normal
