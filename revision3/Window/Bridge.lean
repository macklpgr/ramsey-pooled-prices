import Window.Branch
import Window.Remove

/-! A finite-window exclusion criterion. Neither branch is allowed to
observe the other colour's choice. Both face the same original colour. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory Filter Heat.Marks
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M} {a : Model Ω M}
  {G : M → ℝ} {j : Bool}

structure Bid (p : Mix B G) (a : Model Ω M) (μ : Measure Ω)
    (j : Bool) (t W U F : ℝ) : Prop where
  base : p.x = a.jump j
  tilt : ∀ i, a.B j t i ≤ p.y i
  rational : RationalTest t
  hw : 0 ≤ W
  mixed : W*a.cost (.mixed j t) ≤ U
  deleted : W*a.cost (.deleted j t) ≤ F
  available : Available μ B a j

def cost (p : Mix B G) (b : M → ℝ) (U F : ℝ) :=
  (1-p.d)*(U*exp (-moment B p.x)) + p.d*(F*exp (-moment B b))

namespace Bid
variable {p q : Mix B G} {t W U F U' F' : ℝ} {T : Test}

def offer (h : Bid p a μ j t W U F) : Offer μ B a j :=
  ⟨t,W,U,F,p.y,p.d,h.rational,h.hw,h.mixed,h.deleted,p.byy,h.tilt,
    p.hd.le,p.top,h.available⟩

lemma charged (h : Bid p a μ j t W U F) :
    h.offer.charge = cost p (a.B j t) U F := by
  unfold Offer.charge offer cost
  simp only [h.base]

lemma paid (h : Bid p a μ j t W U F) (w : Ω) :
    h.offer.score w = (density B G w * exp (-penalty B a w)) *
      (p.Q w * (W * exp (regular a j t w))) := by
  have e (D : M → ℝ) : exp (logWeight B a D w) =
      density B D w * exp (-penalty B a w) := by
    rw [logWeight,sub_eq_add_neg _ (penalty ..),exp_add]; rfl
  unfold Offer.score offer Mix.Q lr
  simp only [e,h.base]
  have := density_pos B G w
  field_simp

lemma select (r : Bid p a μ true T.t T.u U F) (b : Bid q a μ false T.s T.v U' F') (w : Ω) :
    ENNReal.ofReal (density B G w) * guardedPrice T (rest B a w) (p.Q w) (q.Q w) =
      ENNReal.ofReal (min (r.offer.score w) (b.offer.score w)) := by
  rw [r.paid,b.paid,guardedPrice,price,rest,← mul_assoc,
    ← ENNReal.ofReal_mul (density_pos ..).le,← ENNReal.ofReal_mul
      (mul_nonneg (density_pos ..).le (exp_pos _).le),
    mul_min_of_nonneg _ _ (mul_nonneg (density_pos ..).le (exp_pos _).le)]
  simp only [Test.red,Test.blue,pair,regular,Bool.not_true,Bool.not_false,
    add_comm (T.s * a.regular true w)]

theorem upper [IsProbabilityMeasure μ] (hl : Local B a)
    (hb : Background B a μ) (bg : Bdd B G) (ha : Associated (μ.map (pair a)))
    (r : Bid p a μ true T.t T.u U F) (b : Bid q a μ false T.s T.v U' F') :
    (∫⁻ u, ∫⁻ z, price T (p.Q u) (q.Q u) z ∂independent (μ.map (pair a)) ∂change B μ G) ≤
      ENNReal.ofReal (cost p (a.B true T.t) U F + cost q (a.B false T.s) U' F') +
      ∫⁻ w, loss B a T w ∂μ := by
  have := hl.finite
  apply (p.remove q hb bg T ha).trans
  apply add_le_add_left
  simp_rw [select r b]
  rw [← r.charged,← b.charged]
  exact Offer.minimum_bound hl r.offer b.offer

end Bid

def correction (A C K R r x y : ℝ) :=
  K+A*x+C*y-R*((x-1)^2+(y-1)^2-r*(x-1)*(y-1))

def Supports (ν : Measure Plane) (T : Test) (A C K R r : ℝ) :=
  ∀ x y : ℝ, 0 < x → 0 < y →
    ENNReal.ofReal (correction A C K R r x y) ≤ ∫⁻ z, price T x y z ∂ν

lemma mean_correction [IsProbabilityMeasure μ] [IsFiniteMeasure B.intensity]
    (h : Transform B μ) (bg : Bdd B G) (p q : Mix B G)
    (A C K : ℝ) {R r : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ r) :
    K+A+C-R*(Mix.variance p.d p.z + Mix.variance q.d q.z) ≤
      ∫ w, correction A C K R r (p.Q w) (q.Q w) ∂change B μ G := by
  let ν := change B μ G
  have := change_prob h bg
  obtain ⟨ip,hp⟩ := p.mean h bg
  obtain ⟨iq,hq⟩ := q.mean h bg
  have ipp := (p.product p h bg).1
  have iqq := (q.product q h bg).1
  have ipq := (p.product q h bg).1
  have e (w : Ω) : correction A C K R r (p.Q w) (q.Q w) =
      (A+R*(2-r))*p.Q w+(C+R*(2-r))*q.Q w -
      R*(p.Q w*p.Q w+q.Q w*q.Q w) + R*r*(p.Q w*q.Q w) - (R*(2-r)-K) := by
    unfold correction; ring
  simp_rw [e]
  have i₁ := (ip.const_mul (A+R*(2-r))).add (iq.const_mul (C+R*(2-r)))
  have i₂ := (ipp.add iqq).const_mul R
  have i₃ := ipq.const_mul (R*r)
  erw [integral_sub ((i₁.sub i₂).add i₃) (integrable_const _),
    integral_add (i₁.sub i₂) i₃,integral_sub i₁ i₂,
    integral_add (ip.const_mul _) (iq.const_mul _),integral_const_mul,
    integral_const_mul,integral_const_mul,integral_const_mul,integral_add ipp iqq,
    hp,hq,p.second h bg,q.second h bg,integral_const]
  simp only [probReal_univ,one_smul]
  linarith only [mul_le_mul_of_nonneg_left (p.correlation q h bg) (mul_nonneg hr hl)]

lemma integral_le (v : Measure Ω) (f : Ω → ℝ) :
    ENNReal.ofReal (∫ x, f x ∂v) ≤ ∫⁻ x, ENNReal.ofReal (f x) ∂v := by
  by_cases hi : Integrable f v
  · rw [integral_eq_lintegral_pos_part_sub_lintegral_neg_part hi]
    exact (ENNReal.ofReal_mono (sub_le_self _ ENNReal.toReal_nonneg)).trans
      ENNReal.ofReal_toReal_le
  · simp [integral_undef hi]

theorem lower [IsProbabilityMeasure μ] [IsFiniteMeasure B.intensity]
    (h : Transform B μ) (bg : Bdd B G) (p q : Mix B G)
    {ν : Measure Plane} {T : Test} {A C K R r : ℝ} (hr : 0 ≤ R) (hl : 0 ≤ r)
    (hs : Supports ν T A C K R r) :
    ENNReal.ofReal (K+A+C-R*(Mix.variance p.d p.z + Mix.variance q.d q.z)) ≤
      ∫⁻ u, ∫⁻ z, price T (p.Q u) (q.Q u) z ∂ν ∂change B μ G := by
  apply (ENNReal.ofReal_mono (mean_correction h bg p q A C K hr hl)).trans
  apply le_trans _ (lintegral_mono fun w => hs _ _ (p.pos w) (q.pos w))
  exact integral_le _ _

#print axioms Bid.upper
#print axioms lower
end Heat.Window
