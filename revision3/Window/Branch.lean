import Subthree.Direct

/-! A mixture of the unshifted regular bid and an ordered bid,
    specialized to the extracted law on a bounded window. -/
noncomputable section
namespace Heat.Marks
open Ramsey Real MeasureTheory Subthree.Poisson

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {B : Window Ω M} {a : Model Ω M} {μ : Measure Ω} {j : Bool}
  {t W U F d : ℝ} {D : M → ℝ}

/-- The unshifted term in the additive mixture. The full-configuration
    analogue is Subthree.Poisson.direct. -/
theorem regular_bid (h : Local B a) (ha : Available μ B a j) (ht : RationalTest t)
    (hw : 0 ≤ W) (hu : W*a.cost (.mixed j t) ≤ U) :
    Bound μ (target B a (a.jump j) j t W) (U*exp (-moment B (a.jump j))) := by
  let _ := h.finite
  have hr : Bound μ (pay a.colour j (a.score (.mixed j t))) (a.cost (.mixed j t)) := by
    obtain ⟨r,rfl⟩ := ht
    exact (ha r).2
  apply (hr.mul (mul_nonneg hw (exp_pos (-moment B (a.jump j))).le)).mono
  · intro w
    unfold target
    rw [pay_eq,pay_eq]
    split
    · rw [mul_assoc,← exp_add]
      apply mul_le_mul_of_nonneg_left _ hw
      apply exp_le_exp.mpr
      have hh := err_le a B j w (show (0:ℝ) ∈ Set.Icc 0 1 from ⟨le_rfl,zero_le_one⟩)
      unfold error at hh
      unfold regular logWeight compensator moment mass Model.score
      rw [integral_sub (h.bdd j).normed.int (h.bdd j).int]
      simp only [Mode.eval,Model.totalScore]
      linarith only [hh]
    · simp
  · linarith only [mul_le_mul_of_nonneg_right hu (exp_pos (-moment B (a.jump j))).le]

/-- An arbitrary mixture remains valid against the same colour choice.
    The compensated test uses D = g_j, subject to D ≥ b_j. -/
theorem mixture_bid (h : Local B a) (ha : Available μ B a j) (ht : RationalTest t)
    (hw : 0 ≤ W) (hu : W*a.cost (.mixed j t) ≤ U)
    (hf : W*a.cost (.deleted j t) ≤ F) (bd : Bdd B D) (hd : ∀ i, a.B j t i ≤ D i)
    (hd₀ : 0 ≤ d) (hd₁ : d ≤ 1) :
    Bound μ (fun w => (1-d)*target B a (a.jump j) j t W w + d*target B a D j t W w)
      ((1-d)*(U*exp (-moment B (a.jump j)))+d*(F*exp (-moment B (a.B j t)))) := by
  have hr := (regular_bid h ha ht hw hu).mul (sub_nonneg.mpr hd₁)
  have hl := (direct h ha ht hw hf bd hd).mul hd₀
  have hu₀ := (mul_nonneg hw (a.cost_nonneg _)).trans hu
  have hf₀ := (mul_nonneg hw (a.cost_nonneg _)).trans hf
  exact hr.add hl (mul_nonneg (sub_nonneg.mpr hd₁) (mul_nonneg hu₀ (exp_pos _).le))
    (mul_nonneg hd₀ (mul_nonneg hf₀ (exp_pos _).le))
    (measurable_const.mul (meas_target B a _ j t W (a.jumpMeas j)))


/-- One chosen tilt for one arm, including its actual window prices. -/
structure Offer (μ : Measure Ω) (B : Window Ω M) (a : Model Ω M) (j : Bool) where
  t : ℝ
  W : ℝ
  U : ℝ
  F : ℝ
  D : M → ℝ
  d : ℝ
  rational : RationalTest t
  hw : 0 ≤ W
  hu : W*a.cost (.mixed j t) ≤ U
  hf : W*a.cost (.deleted j t) ≤ F
  bd : Bdd B D
  hd : ∀ i, a.B j t i ≤ D i
  hd₀ : 0 ≤ d
  hd₁ : d ≤ 1
  ha : Available μ B a j

namespace Offer

variable (o : Offer μ B a j)

def charge := (1-o.d)*(o.U*exp (-moment B (a.jump j)))+
    o.d*(o.F*exp (-moment B (a.B j o.t)))

def marked (w : Ω) := (1-o.d)*target B a (a.jump j) j o.t o.W w +
    o.d*target B a o.D j o.t o.W w

/-- The score before conditioning on the chosen colour. This is the
    regular score times the outside penalty and the *unnormalized* mixture. -/
def score (w : Ω) := o.W*exp (regular a j o.t w)*
    ((1-o.d)*exp (logWeight B a (a.jump j) w)+o.d*exp (logWeight B a o.D w))

lemma bound (h : Local B a) : Bound μ o.marked o.charge :=
  mixture_bid h o.ha o.rational o.hw o.hu o.hf o.bd o.hd o.hd₀ o.hd₁

lemma nonneg : 0 ≤ o.charge := by
  have hu := (mul_nonneg o.hw (a.cost_nonneg _)).trans o.hu
  have hf := (mul_nonneg o.hw (a.cost_nonneg _)).trans o.hf
  exact add_nonneg (mul_nonneg (sub_nonneg.mpr o.hd₁) (mul_nonneg hu (exp_pos _).le))
    (mul_nonneg o.hd₀ (mul_nonneg hf (exp_pos _).le))

lemma measurable : Measurable o.marked :=
  (measurable_const.mul (meas_target B a _ j o.t o.W (a.jumpMeas j))).add
    (measurable_const.mul (meas_target B a _ j o.t o.W o.bd.meas))

lemma selected (w : Ω) : o.marked w = if j = a.colour w then o.score w else 0 := by
  unfold marked target score
  rw [pay_eq,pay_eq]
  split
  · rw [exp_add,exp_add]
    ring
  · simp

theorem minimum_bound (h : Local B a)
    (red : Offer μ B a true) (blue : Offer μ B a false) :
    Bound μ (fun w => min (red.score w) (blue.score w)) (red.charge+blue.charge) := by
  apply ((red.bound h).add (blue.bound h) red.nonneg blue.nonneg red.measurable).mono _ le_rfl
  intro w
  rw [red.selected,blue.selected]
  cases a.colour w
  · simp
  · simp

end Offer
open Subthree.Compare
open scoped ENNReal

/-- An integrable majorant for removing the window penalty even if the
    two regular variables are dependent. No spectral estimate is used. -/
theorem unperturbed {windows : ℕ → Window Ω M} {T : Test} {R C : ℝ}
    (he : Exhausts windows a μ)
    (hl : ∀ n, Local (windows n) a)
    (ha : ∀ n, Background (windows n) a μ ∧ ∀ j, Available μ (windows n) a j)
    (ht : RationalTest T.t) (hs : RationalTest T.s)
    (hr : T.u*a.cost (.deleted true T.t) ≤ R)
    (hc : T.v*a.cost (.deleted false T.s) ≤ C) :
    (∫⁻ z, T.score z ∂μ.map (pair a)) ≤ ENNReal.ofReal (R+C) := by
  apply he.compare
  apply Filter.Eventually.of_forall
  intro n
  let _ := (hl n).finite
  obtain ⟨hb,hv⟩ := ha n
  have hd := ((hl n).linear true T.t).high ((hl n).linear false T.s)
  have hm := direct (hl n) (hv true) ht T.hu.le hr hd (fun _ => le_max_left _ _)
  have hn := direct (hl n) (hv false) hs T.hv.le hc hd (fun _ => le_max_right _ _)
  have hR := (mul_nonneg T.hu.le (a.cost_nonneg _)).trans hr
  have hC := (mul_nonneg T.hv.le (a.cost_nonneg _)).trans hc
  apply Subthree.Poisson.common hb hd.meas (fun i =>
    le_max_of_le_left ((hl n).nn true T.ht.1 i)) hd.normed.int hm hn
      (mul_nonneg hR (exp_pos _).le) (mul_nonneg hC (exp_pos _).le)
  exact add_le_add (mul_le_of_le_one_right hR
    (exp_le_one_iff.mpr (neg_nonpos.mpr (moment_nn _ _))))
    (mul_le_of_le_one_right hC (exp_le_one_iff.mpr (neg_nonpos.mpr (moment_nn _ _))))

end Heat.Marks

#print axioms Heat.Marks.Offer.minimum_bound
#print axioms Heat.Marks.unperturbed
