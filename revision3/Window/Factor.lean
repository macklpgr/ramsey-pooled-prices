import Window.Laplace

/-! The window sums may be observed jointly, with the outside penalty
and the regular pair kept together. The selected colour is never observed. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory ProbabilityTheory Filter
open scoped ENNReal Topology

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ ν : Measure Ω} {B : Subthree.Poisson.Window Ω M} {a : Model Ω M}
  {D H G : M → ℝ}

def Transform (B : Subthree.Poisson.Window Ω M) (μ : Measure Ω) :=
  ∀ D, Bdd B D → Formula B μ D

lemma transform_of_positive [IsFiniteMeasure B.intensity] [IsFiniteMeasure μ]
    (h : ∀ D, Bdd B D → (∀ i, 0 ≤ D i) → Formula B μ D) : Transform B μ := by
  intro D hd
  have hp := hd.high (Bdd.const B 0)
  have e : D = fun x => max (D x) 0 - (max (D x) 0 - D x) := by funext; ring
  rw [e]
  exact signed h hp (hp.sub hd) (fun _ => le_max_right _ _)
    (fun _ => sub_nonneg.mpr (le_max_left _ _))

lemma background_restrict [IsFiniteMeasure B.intensity] [IsFiniteMeasure μ]
    (h : Background B a μ) {s : Set (Plane × ℝ)} (hs : MeasurableSet s) :
    Transform B (μ.restrict (rest B a ⁻¹' s)) := by
  let F : Plane × ℝ → ℝ≥0∞ := s.indicator 1
  have hm : Measurable F := measurable_one.indicator hs
  have he : μ.withDensity (F ∘ rest B a) = μ.restrict (rest B a ⁻¹' s) := by
    rw [← withDensity_indicator_one ((rest_meas B a) hs)]
    congr 1
  have : IsFiniteMeasure (μ.withDensity (F ∘ rest B a)) := he.symm ▸ inferInstanceAs
    (IsFiniteMeasure (μ.restrict (rest B a ⁻¹' s)))
  rw [← he]
  exact transform_of_positive fun _ => positive h hm

lemma background [IsFiniteMeasure B.intensity] [IsFiniteMeasure μ]
    (h : Background B a μ) : Transform B μ := by
  simpa using background_restrict h MeasurableSet.univ

lemma tilt_finite {X : Ω → ℝ} (hi : Integrable (fun w => exp (X w)) μ) :
    IsFiniteMeasure (tilt μ X) :=
  isFiniteMeasure_withDensity ((hasFiniteIntegral_iff_ofReal
    (Eventually.of_forall fun _ => (exp_pos _).le)).mp hi.hasFiniteIntegral).ne

lemma map_unique [IsFiniteMeasure μ] [IsFiniteMeasure ν] {X : Ω → ℝ}
    (hx : Measurable X) (hi : ∀ t, t ∈ integrableExpSet X μ)
    (he : mgf X μ = mgf X ν) : μ.map X = ν.map X := by
  have hh := congrFun he 0
  have hu : μ Set.univ = ν Set.univ := by
    apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
    simpa [mgf,Measure.real] using hh
  have hz : μ = 0 ↔ ν = 0 := by rw [← Measure.measure_univ_eq_zero,hu,Measure.measure_univ_eq_zero]
  apply Measure.ext_of_complexMGF_eq hx.aemeasurable hx.aemeasurable
  funext z
  apply eqOn_complexMGF_of_mgf' he hz
  simp [Set.eq_univ_of_forall hi]

def Agree (B : Subthree.Poisson.Window Ω M) (μ ν : Measure Ω) :=
  ∀ D, Bdd B D → ∫ w, exp (sumAt B D w) ∂μ = ∫ w, exp (sumAt B D w) ∂ν

def FiniteExp (B : Subthree.Poisson.Window Ω M) (μ : Measure Ω) :=
  ∀ D, Bdd B D → Integrable (fun w => exp (sumAt B D w)) μ

lemma Agree.restrict (h : Agree B μ ν) (u : FiniteExp B μ) (v : FiniteExp B ν)
    (bg : Bdd B G) {s : Set ℝ} (hs : MeasurableSet s) :
    Agree B (μ.restrict (sumAt B G ⁻¹' s)) (ν.restrict (sumAt B G ⁻¹' s)) := by
  intro D bd
  have hm : Measurable (sumAt B D) := B.samples _ bd.meas
  have hn : Measurable (sumAt B G) := B.samples _ bg.meas
  have := tilt_finite (X := sumAt B D) (u D bd)
  have := tilt_finite (X := sumAt B D) (v D bd)
  have eq (t : ℝ) (w : Ω) : sumAt B (fun i => D i+t*G i) w =
      sumAt B D w + t*sumAt B G w := by
    simp only [sumAt,Points.total,Finset.sum_add_distrib,Finset.mul_sum]
  have hp : (tilt μ (sumAt B D)).map (sumAt B G) = (tilt ν (sumAt B D)).map (sumAt B G) := by
    apply map_unique hn
    · intro t
      apply tilt_int hm hn
      simpa only [eq] using u _ (bd.add (bg.scale t))
    · funext t
      rw [tilt_mgf hm,tilt_mgf hm]
      simpa only [eq] using h _ (bd.add (bg.scale t))
  have he := congrArg (fun m : Measure ℝ => m s) hp
  rw [Measure.map_apply hn hs,Measure.map_apply hn hs,tilt,tilt,
    withDensity_apply _ (hn hs),withDensity_apply _ (hn hs)] at he
  rw [integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall fun _ => (exp_pos _).le)
    hm.exp.aestronglyMeasurable, integral_eq_lintegral_of_nonneg_ae
    (Eventually.of_forall fun _ => (exp_pos _).le) hm.exp.aestronglyMeasurable, he]

variable {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
def Observable (B : Subthree.Poisson.Window Ω M) (f : Ω → E) :=
  Measurable f ∧ ∀ {μ ν : Measure Ω}, IsFiniteMeasure μ → IsFiniteMeasure ν →
    FiniteExp B μ → FiniteExp B ν → Agree B μ ν → μ.map f = ν.map f

lemma agree_mass [IsFiniteMeasure μ] [IsFiniteMeasure ν] (h : Agree B μ ν) :
    μ Set.univ = ν Set.univ := by
  apply (ENNReal.toReal_eq_toReal_iff' (measure_ne_top _ _) (measure_ne_top _ _)).mp
  simpa [sumAt,Points.total,Measure.real] using h _ (Bdd.const B 0)

lemma observe (hd : Bdd B D) : Observable B (sumAt B D) := by
  have hm : Measurable (sumAt B D) := B.samples _ hd.meas
  refine ⟨hm,?_⟩
  intro μ ν hμ hν u v h
  ext s hs
  rw [Measure.map_apply hm hs,Measure.map_apply hm hs]
  simpa using agree_mass (h.restrict u v hd hs)

lemma prepend {f : Ω → E} (hd : Bdd B D) (hf : Observable B f) :
    Observable B (fun w => (sumAt B D w, f w)) := by
  have hm : Measurable (sumAt B D) := B.samples _ hd.meas
  have hp := hm.prodMk hf.1
  refine ⟨hp,?_⟩
  intro μ ν hμ hν u v h
  apply Measure.ext_prod
  intro s t hs ht
  have he := hf.2 inferInstance inferInstance (fun i hi => (u i hi).restrict)
    (fun i hi => (v i hi).restrict) (h.restrict u v hd hs)
  have he' := congrArg (fun m : Measure E => m t) he
  rw [Measure.map_apply hf.1 ht,Measure.map_apply hf.1 ht, Measure.restrict_apply (hf.1 ht),
    Measure.restrict_apply (hf.1 ht), Set.inter_comm] at he'
  rw [Measure.map_apply hp (hs.prod ht),Measure.map_apply hp (hs.prod ht)]
  exact he'

theorem factor [IsFiniteMeasure B.intensity] [IsProbabilityMeasure μ] {f : Ω → E}
    (hb : Background B a μ) (hf : Observable B f) :
    μ.map (fun w => (rest B a w,f w)) = (μ.map (rest B a)).prod (μ.map f) := by
  symm
  apply Measure.prod_eq
  intro s t hs ht
  let S := rest B a ⁻¹' s
  have ht₀ := background hb
  have hS : Transform B (μ.restrict S) := background_restrict hb hs
  have : IsFiniteMeasure (μ S • μ) := ⟨by simp [Measure.smul_apply,measure_lt_top]⟩
  have ha : Agree B (μ.restrict S) (μ S • μ) := by
    intro D hd
    rw [(hS D hd).2,integral_smul_measure,(ht₀ D hd).2]
    simp [smul_eq_mul]
  have e := hf.2 inferInstance inferInstance (fun i hi => (hS i hi).1)
    (fun i hi => (ht₀ i hi).1.smul_measure (measure_ne_top μ S)) ha
  have ee := congrArg (fun m : Measure E => m t) e
  rw [Measure.map_apply hf.1 ht,Measure.map_apply hf.1 ht,Measure.restrict_apply (hf.1 ht),
    Set.inter_comm,Measure.smul_apply,smul_eq_mul] at ee
  rw [Measure.map_apply ((rest_meas B a).prodMk hf.1) (hs.prod ht),
    Measure.map_apply (rest_meas B a) hs,Measure.map_apply hf.1 ht]
  exact ee

#print axioms factor
end Heat.Window
