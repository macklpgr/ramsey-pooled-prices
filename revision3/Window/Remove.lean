import Window.Mixture

/-! Pass from the guarded minimum to an independent product.
The error term is uniform over the two choices of likelihood. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory Filter
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M} {a : Model Ω M}
  {G : M → ℝ}

def loss (B : Subthree.Poisson.Window Ω M) (a : Model Ω M) (T : Test) (w : Ω) :=
  ENNReal.ofReal (1-exp (-penalty B a w)) * T.score (pair a w)

lemma loss_limit {C : ℕ → Subthree.Poisson.Window Ω M} (he : Exhausts C a μ) {T : Test}
    (hf : (∫⁻ z, T.score z ∂μ.map (pair a)) ≠ ∞) :
    Tendsto (fun n => ∫⁻ w, loss (C n) a T w ∂μ) atTop (𝓝 0) := by
  rw [lintegral_map T.measurable (pair_meas a)] at hf
  have lim : ∀ᵐ w ∂μ, Tendsto (fun n => loss (C n) a T w) atTop (𝓝 0) := by
    filter_upwards [he] with w hw
    have hp : Tendsto (fun n => penalty (C n) a w) atTop (𝓝 0) := by
      simpa [penalty] using (hw true).abs.add (hw false).abs
    have hh := ENNReal.tendsto_ofReal ((tendsto_const_nhds (x := (1:ℝ))).sub hp.neg.rexp)
    simpa [loss] using ENNReal.Tendsto.mul_const (b := T.score (pair a w)) hh
      (Or.inr (show T.score (pair a w) ≠ ∞ from ENNReal.ofReal_ne_top))
  have hm (n) : Measurable (loss (C n) a T) :=
    (measurable_const.sub (penalty_meas _ _).neg.exp).ennreal_ofReal.mul
      (T.measurable.comp (pair_meas _))
  have hb (n) : loss (C n) a T ≤ᵐ[μ] fun w => T.score (pair a w) := by
    filter_upwards with w
    exact mul_le_of_le_one_left (bot_le) (ENNReal.ofReal_le_one.mpr
      (sub_le_self _ (exp_pos _).le))
  simpa using (tendsto_lintegral_of_dominated_convergence
    (f := fun _ => 0) _ hm hb hf lim)

def price (T : Test) (x y : ℝ) (z : Plane) :=
  ENNReal.ofReal (min (x*T.red z) (y*T.blue z))

lemma price_meas (T : Test) (x y : ℝ) : Measurable (price T x y) := by
  unfold price Test.red Test.blue; fun_prop

lemma price_assoc {ν : Measure Plane} [IsFiniteMeasure ν] (h : Associated ν)
    (T : Test) {x y : ℝ} (hx : 0 < x) (hy : 0 < y) :
    (∫⁻ z, price T x y z ∂independent ν) ≤ ∫⁻ z, price T x y z ∂ν := by
  let S : Test := ⟨x*T.u,y*T.v,T.t,T.s,mul_pos hx T.hu,mul_pos hy T.hv,T.ht,T.hs⟩
  simpa only [S,price,Test.score,Test.red,Test.blue,mul_assoc] using S.associated h

variable {ν : Measure Ω} {p q : Ω → ℝ}

lemma avg_price (T : Test) (z : Plane)
    (hp : (∫⁻ w, ENNReal.ofReal (p w) ∂ν) = 1)
    (hq : (∫⁻ w, ENNReal.ofReal (q w) ∂ν) = 1)
    (np : ∀ w, 0 ≤ p w) (nq : ∀ w, 0 ≤ q w) :
    (∫⁻ w, price T (p w) (q w) z ∂ν) ≤ T.score z := by
  simp only [price,Test.score,ENNReal.ofReal_min,ENNReal.ofReal_mul (np _),
    ENNReal.ofReal_mul (nq _)]
  apply le_min
  · apply (lintegral_mono fun w => min_le_left _ _).trans
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,hp,one_mul]
  · apply (lintegral_mono fun w => min_le_right _ _).trans
    rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,hq,one_mul]

def guardedPrice (T : Test) (z : Plane × ℝ) (x y : ℝ) :=
  ENNReal.ofReal (exp (-z.2)) * price T x y z.1

lemma guarded_avg (T : Test) (w : Ω)
    (hp : (∫⁻ u, ENNReal.ofReal (p u) ∂ν) = 1)
    (hq : (∫⁻ u, ENNReal.ofReal (q u) ∂ν) = 1)
    (np : ∀ u, 0 ≤ p u) (nq : ∀ u, 0 ≤ q u) :
    (∫⁻ u, price T (p u) (q u) (pair a w) ∂ν) ≤
    (∫⁻ u, guardedPrice T (rest B a w) (p u) (q u) ∂ν) + loss B a T w := by
  have hn : 0 ≤ 1-exp (-penalty B a w) :=
    sub_nonneg.mpr (exp_le_one_iff.mpr (neg_nonpos.mpr
      (add_nonneg (abs_nonneg _) (abs_nonneg _))))
  have hu : ENNReal.ofReal (exp (-penalty B a w)) +
      ENNReal.ofReal (1-exp (-penalty B a w)) = 1 := by
    rw [← ENNReal.ofReal_add (exp_pos _).le hn,add_sub_cancel,ENNReal.ofReal_one]
  unfold guardedPrice rest loss
  rw [lintegral_const_mul' _ _ ENNReal.ofReal_ne_top]
  apply le_trans _ (add_le_add (le_refl _) (mul_le_mul_right
    (avg_price T (pair a w) hp hq np nq) _))
  simp only [← add_mul,hu,one_mul,le_refl]

lemma Observable.comp {E F : Type} [MeasurableSpace E] [MeasurableSpace F]
    {f : Ω → E} {g : E → F} (hf : Observable B f) (hg : Measurable g) :
    Observable B (g ∘ f) := by
  refine ⟨hg.comp hf.1,?_⟩
  intro μ ν hμ hν u v h
  rw [← Measure.map_map hg hf.1,← Measure.map_map hg hf.1,hf.2 hμ hν u v h]

namespace Mix
variable (m n : Mix B G)

lemma pos (w : Ω) : 0 < m.Q w :=
  add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr m.top) (lr_pos ..).le)
    (mul_pos m.hd (lr_pos ..))

lemma measurable (bg : Bdd B G) : Measurable m.Q :=
  (measurable_const.mul (lr_meas bg m.bx)).add (measurable_const.mul (lr_meas bg m.byy))

lemma observe_pair (bg : Bdd B G) :
    Observable B (fun w => (density B G w, m.Q w, n.Q w)) := by
  let φ (s : ℝ × ℝ × ℝ × ℝ × ℝ) :=
    let g := exp (s.1 - compensator B G)
    (g,(1-m.d)*(exp (s.2.1-compensator B m.x)/g) +
        m.d*(exp (s.2.2.1-compensator B m.y)/g),
      (1-n.d)*(exp (s.2.2.2.1-compensator B n.x)/g) +
        n.d*(exp (s.2.2.2.2-compensator B n.y)/g))
  exact (prepend bg (prepend m.bx (prepend m.byy (prepend n.bx (observe n.byy))))).comp
    (show Measurable φ by unfold φ; fun_prop)

variable [IsProbabilityMeasure μ] [IsFiniteMeasure B.intensity]
lemma move (hb : Background B a μ) (bg : Bdd B G) (T : Test) :
    (∫⁻ w, ∫⁻ u, guardedPrice T (rest B a w) (m.Q u) (n.Q u) ∂change B μ G ∂μ) =
    ∫⁻ w, ENNReal.ofReal (density B G w) * guardedPrice T (rest B a w) (m.Q w) (n.Q w) ∂μ := by
  let φ (z : (Plane × ℝ) × ℝ × ℝ × ℝ) :=
    ENNReal.ofReal z.2.1 * guardedPrice T z.1 z.2.2.1 z.2.2.2
  have hm : Measurable φ := by unfold φ guardedPrice price Test.red Test.blue; fun_prop
  have ho := m.observe_pair n bg
  have he := factor hb ho
  rw [Measure.map_prod_map _ _ (rest_meas B a) ho.1] at he
  have e := congrArg (fun v => ∫⁻ z, φ z ∂v) he
  rw [lintegral_map hm ((rest_meas B a).prodMk ho.1),
    lintegral_map hm ((rest_meas B a).prodMap ho.1)] at e
  erw [lintegral_prod _ (hm.comp
      ((rest_meas B a).prodMap ho.1)).aemeasurable] at e
  refine Eq.trans ?_ e.symm
  apply lintegral_congr
  intro w
  have hg : Measurable (fun u => guardedPrice T (rest B a w) (m.Q u) (n.Q u)) := by
    unfold guardedPrice price
    have := m.measurable bg
    have := n.measurable bg
    fun_prop
  exact lintegral_withDensity_eq_lintegral_mul μ (density_meas bg).ennreal_ofReal hg

omit [IsFiniteMeasure B.intensity] in
lemma normalized (h : Transform B μ) (bg : Bdd B G) :
    (∫⁻ u, ENNReal.ofReal (m.Q u) ∂change B μ G) = 1 := by
  rw [← ofReal_integral_eq_lintegral_ofReal (m.mean h bg).1
    (Eventually.of_forall m.nn),(m.mean h bg).2,ENNReal.ofReal_one]

theorem remove (hb : Background B a μ) (bg : Bdd B G) (T : Test)
    (ha : Associated (μ.map (pair a))) :
    (∫⁻ u, ∫⁻ z, price T (m.Q u) (n.Q u) z ∂independent (μ.map (pair a)) ∂change B μ G) ≤
    (∫⁻ w, ENNReal.ofReal (density B G w) * guardedPrice T (rest B a w) (m.Q w) (n.Q w) ∂μ) +
      ∫⁻ w, loss B a T w ∂μ := by
  have h := background hb
  have := change_prob h bg
  have hm := m.measurable bg
  have hn := n.measurable bg
  have hp := pair_meas a
  have hl : Measurable (loss B a T) :=
    (measurable_const.sub (penalty_meas _ _).neg.exp).ennreal_ofReal.mul
      (T.measurable.comp (pair_meas _))
  have hs : Measurable (Function.uncurry (fun u w => price T (m.Q u) (n.Q u) (pair a w))) := by
    have := a.regMeas true
    have := a.regMeas false
    unfold Function.uncurry price Test.red Test.blue; fun_prop
  have h1 (u : Ω) : (∫⁻ z, price T (m.Q u) (n.Q u) z ∂independent (μ.map (pair a))) ≤
      ∫⁻ w, price T (m.Q u) (n.Q u) (pair a w) ∂μ := by
    rw [← lintegral_map (price_meas T (m.Q u) (n.Q u)) hp]
    exact price_assoc ha T (m.pos u) (n.pos u)
  apply (lintegral_mono h1).trans
  rw [lintegral_lintegral_swap hs.aemeasurable,← m.move n hb bg T,← lintegral_add_right _ hl]
  exact lintegral_mono fun w => guarded_avg T w (m.normalized h bg)
    (n.normalized h bg) m.nn n.nn

end Mix

theorem uniform_limit {C : ℕ → Subthree.Poisson.Window Ω M} (he : Exhausts C a μ)
    {T : Test} (hf : (∫⁻ z, T.score z ∂μ.map (pair a)) ≠ ∞)
    {x y : ℝ} (h : ∀ n, ENNReal.ofReal x ≤ ENNReal.ofReal y +
      ∫⁻ w, loss (C n) a T w ∂μ) (hy : 0 ≤ y) : x ≤ y := by
  apply (ENNReal.ofReal_le_ofReal_iff hy).mp
  have ht := (tendsto_const_nhds (x := ENNReal.ofReal y)).add (loss_limit he hf)
  rw [add_zero] at ht
  exact ge_of_tendsto ht (Eventually.of_forall h)

#print axioms Mix.remove
#print axioms uniform_limit
end Heat.Window
