import Subthree.Charge
import Subthree.EntropyCharge

/-! A price keeps its scalar exclusion at a smaller density when the opposite
weight decreases. The regular fee uses independent thinning of failures. -/
noncomputable section
namespace Move
open Subthree Subthree.Regular Subthree.Numeric Real MeasureTheory Set Finset

/-- The factor in the first moments on passing from density e to d. -/
def odds (e d : ℝ) := e*(1-d)/(d*(1-e))

lemma odds_nn {e d : ℝ} (he : 0 < e) (hd : 0 < d) (hd' : d ≤ 1) (he' : e < 1) :
    0 ≤ odds e d :=
  div_nonneg (mul_nonneg he.le (sub_nonneg.mpr hd')) (mul_nonneg hd.le (sub_nonneg.mpr he'.le))

lemma odds_le {e d : ℝ} (he : 0 < e) (h : e ≤ d) (he' : e < 1) : odds e d ≤ 1 := by
  unfold odds
  rw [div_le_one (mul_pos (he.trans_le h) (sub_pos.mpr he'))]
  nlinarith only [h]

def shrink (p : Profile) (a : ℝ) (ha : 0 ≤ a) : Profile :=
  ⟨p.n,a*p.b,fun i => a*p.θ i,mul_nonneg ha p.hb,fun i => mul_nonneg ha (p.hθ i)⟩

variable {p : Profile} {e d : ℝ}

lemma score_mean (s : Selection p e) (c v : ℝ) (a : Fin p.n → ℝ) :
    Integrable (s.G.score c v a) s.G.μ ∧ (∫ w, s.G.score c v a w ∂s.G.μ) = c := by
  have h1 := s.moments (c+1) v a
  have h0 := s.moments c v a
  have he : s.G.score c v a = fun w =>
      ((s.G.score (c+1) v a w)^2 - (s.G.score c v a w)^2 - 1)/2 := by
    funext w
    unfold Frame.score
    ring
  have hi := (((h1.1.sub h0.1).sub (integrable_const (1:ℝ))).div_const 2)
  constructor
  · rw [he]; exact hi
  · have : (∫ w, s.G.score c v a w ∂s.G.μ) =
        ∫ w, ((s.G.score (c+1) v a w)^2 - (s.G.score c v a w)^2 - 1)/2 ∂s.G.μ :=
      integral_congr_ae (Filter.Eventually.of_forall fun w => congrFun he w)
    rw [this,integral_div]
    erw [integral_sub (h1.1.sub h0.1) (integrable_const (1:ℝ)),integral_sub h1.1 h0.1]
    rw [h1.2,h0.2]
    simp
    ring

def flip (s : Selection p e) (he : 0 < e) (hd : e ≤ d) (hu : d ≤ 1) (he' : e < 1) :
    Selection (shrink p (odds e d) (odds_nn he (he.trans_le hd) hu he')) d where
  G := s.G
  moments := s.moments
  H w := s.H w + (d-e)/(1-e)*(1-s.H w)
  range := by
    have h1 : 0 < 1-e := sub_pos.mpr he'
    have hb : 0 ≤ (d-e)/(1-e) := div_nonneg (sub_nonneg.mpr hd) h1.le
    have hb' : (d-e)/(1-e) ≤ 1 := (div_le_one h1).mpr (by linarith)
    filter_upwards [s.range] with w hw
    have h := sub_nonneg.mpr hw.2
    exact ⟨add_nonneg hw.1 (mul_nonneg hb h),by nlinarith only [mul_le_mul_of_nonneg_right hb' h]⟩
  mean := by
    have h1 : (1-e) ≠ 0 := (sub_pos.mpr he').ne'
    have hi := (integrable_const (1:ℝ)).sub s.mean.1
    refine ⟨s.mean.1.add (hi.const_mul _),?_⟩
    erw [integral_add s.mean.1 (hi.const_mul _),integral_const_mul,
      integral_sub (integrable_const (1:ℝ)) s.mean.1]
    rw [s.mean.2]
    simp only [integral_const,probReal_univ,smul_eq_mul,mul_one]
    field_simp
    ring
  cross := by
    intro c v (a : Fin p.n → ℝ)
    have h1 : (1-e) ≠ 0 := (sub_pos.mpr he').ne'
    have h2 : d ≠ 0 := (he.trans_le hd).ne'
    obtain ⟨hs,hm⟩ := score_mean s c v a
    have hc := s.cross c v a
    have hf : (fun w => (s.H w + (d-e)/(1-e)*(1-s.H w)) * s.G.score c v a w) =
        fun w => (1-(d-e)/(1-e))*(s.H w*s.G.score c v a w) +
          (d-e)/(1-e)*s.G.score c v a w := by
      funext w; ring
    have hsum : (∑ i, a i * (odds e d*p.θ i)) = odds e d*∑ i, a i*p.θ i := by
      rw [Finset.mul_sum]
      exact Finset.sum_congr rfl fun i _ => by ring
    refine ⟨?_,?_⟩
    · change Integrable (fun w => (s.H w + (d-e)/(1-e)*(1-s.H w)) * s.G.score c v a w) s.G.μ
      rw [hf]
      exact (hc.1.const_mul _).add (hs.const_mul _)
    · change (∫ w, (s.H w + (d-e)/(1-e)*(1-s.H w)) * s.G.score c v a w ∂s.G.μ) =
        d*(c+v*(odds e d*p.b)+∑ i, a i*(odds e d*p.θ i))
      rw [hf]
      erw [integral_add (hc.1.const_mul _) (hs.const_mul _),integral_const_mul,
        integral_const_mul]
      rw [hc.2,hm,hsum]
      generalize (∑ i, a i*p.θ i) = q
      unfold odds
      field_simp
      ring

/-- The loss allowed on nonlinear coefficients at strengths up to r. -/
def rateFactor (a r : ℝ) := a^2*(1-r)/(1-a*r)

lemma f_deriv {x : ℝ} (hx : x < 1) : HasDerivAt f (x/(1-x)) x := by
  have h : HasDerivAt (fun y : ℝ => 1-y) (-1) x := (hasDerivAt_id x).const_sub 1
  have hl := h.log (sub_pos.mpr hx).ne'
  have hh := (hasDerivAt_id x).neg.sub hl
  refine (hh.congr_deriv ?_)
  have : (1-x) ≠ 0 := (sub_pos.mpr hx).ne'
  field_simp
  ring

lemma f_shrink {a r x : ℝ} (_ : 0 ≤ a) (ha' : a ≤ 1) (hr : r < 1)
    (hx : 0 ≤ x) (hxr : x ≤ r) : rateFactor a r*f x ≤ f (a*x) := by
  have har : 0 < 1-a*r := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha') (hx.trans hxr),hr]
  let g := fun y => f (a*y)-rateFactor a r*f y
  have hd (y : ℝ) (hy : y ∈ Icc (0:ℝ) r) :
      HasDerivAt g (a*(a*y/(1-a*y))-rateFactor a r*(y/(1-y))) y := by
    have hy1 : y < 1 := hy.2.trans_lt hr
    have hay : a*y < 1 := (mul_le_of_le_one_left hy.1 ha').trans_lt hy1
    have h := (f_deriv hay).comp y ((hasDerivAt_id y).const_mul a)
    have h' := h.sub ((f_deriv hy1).const_mul (rateFactor a r))
    refine (h'.congr_deriv ?_)
    ring
  have hm : MonotoneOn g (Icc 0 r) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 r)
      (fun y hy => (hd y hy).continuousAt.continuousWithinAt)
      (fun y hy => (hd y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy := interior_subset hy
    rw [(hd y hy).deriv]
    have hy1 : 0 < 1-y := sub_pos.mpr (hy.2.trans_lt hr)
    have hay : 0 < 1-a*y := by
      nlinarith only [mul_nonneg (sub_nonneg.mpr ha') hy.1,hy1]
    have he : a*(a*y/(1-a*y))-rateFactor a r*(y/(1-y)) =
        a^2*y*(1-a)*(r-y)/((1-a*y)*(1-a*r)*(1-y)) := by
      unfold rateFactor
      field_simp
      ring
    rw [he]
    exact div_nonneg (mul_nonneg (mul_nonneg (mul_nonneg (sq_nonneg _) hy.1)
      (sub_nonneg.mpr ha')) (sub_nonneg.mpr hy.2)) (by positivity)
  have h0 : g 0 = 0 := by simp [g,f]
  have h := hm (left_mem_Icc.mpr (hx.trans hxr)) (show x ∈ Icc (0:ℝ) r from ⟨hx,hxr⟩) hx
  rw [h0] at h
  exact sub_nonneg.mp h

lemma rate_le_sq {a r : ℝ} (_ : 0 ≤ a) (ha' : a ≤ 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    rateFactor a r ≤ a^2 := by
  have har : 0 < 1-a*r := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha') hr0,hr]
  unfold rateFactor
  rw [div_le_iff₀ har]
  nlinarith only [mul_nonneg (sq_nonneg a) (mul_nonneg (sub_nonneg.mpr ha') hr0)]

lemma rate_nn {a r : ℝ} (_ : 0 ≤ a) (ha' : a ≤ 1) (hr0 : 0 ≤ r) (hr : r < 1) :
    0 ≤ rateFactor a r := by
  have har : 0 < 1-a*r := by nlinarith only [mul_nonneg (sub_nonneg.mpr ha') hr0,hr]
  exact div_nonneg (mul_nonneg (sq_nonneg _) (sub_nonneg.mpr hr.le)) har.le

theorem cost_shrink {r t : ℝ} (he : 0 < e) (hd : e ≤ d) (hu : d ≤ 1) (he' : e < 1)
    (hr : r < 1) (ht : 0 ≤ t) (htr : t ≤ r) :
    rateFactor (odds e d) r*cost e t ≤ cost d t := by
  have hdp := he.trans_le hd
  have ha := odds_nn he hdp hu he'
  have ha' := odds_le he hd he'
  have hr0 := ht.trans htr
  have hc := rate_nn ha ha' hr0 hr
  have ht1 := htr.trans_lt hr
  rcases hc.eq_or_lt with h0|h0
  · rw [← h0,zero_mul]; exact cost_nn hdp ht ht1
  rw [← le_div_iff₀' h0]
  apply cost_le (div_nonneg (cost_nn hdp ht ht1) h0.le)
  intro p s
  rw [le_div_iff₀' h0]
  refine le_trans ?_ ((flip s he hd hu he').paid hdp ht ht1)
  have hsq := mul_le_mul_of_nonneg_right (rate_le_sq ha ha' hr0 hr)
    (mul_nonneg (sq_nonneg t) (sq_nonneg p.b))
  have hf : rateFactor (odds e d) r*(∑ i, f (t*p.θ i)) ≤
      ∑ i, f (t*(odds e d*p.θ i)) := by
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have h := f_shrink ha ha' hr (mul_nonneg ht (p.hθ i))
      ((mul_le_of_le_one_right ht (s.unit he i)).trans htr)
    rwa [show odds e d*(t*p.θ i) = t*(odds e d*p.θ i) by ring] at h
  unfold Profile.price shrink
  simp only
  nlinarith only [hsq,hf]

#print axioms cost_shrink
end Move
