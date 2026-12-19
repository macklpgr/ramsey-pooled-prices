import Window.Bridge

/-! Reduction to a regular support and deterministic integral inequalities.
Each window may use different mixture fractions. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory Filter Heat.Marks
open scoped ENNReal Topology
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M} {a : Model Ω M}
  {G : M → ℝ} {T : Test} {A C K R r : ℝ}

lemma absorb {x y d : ℝ} {z : ℝ≥0∞}
    (hy : 0 ≤ y) (hd : 0 ≤ d) (h : ENNReal.ofReal (x-d) ≤ ENNReal.ofReal y + z) :
    ENNReal.ofReal x ≤ ENNReal.ofReal (y+d) + z := by
  rw [ENNReal.ofReal_add hy hd,add_right_comm]
  apply le_trans _ (add_le_add_left h (ENNReal.ofReal d))
  conv_lhs => rw [← sub_add_cancel x d]
  exact ENNReal.ofReal_add_le

lemma variance_nn [IsProbabilityMeasure μ] [IsFiniteMeasure B.intensity]
    (h : Transform B μ) (bg : Bdd B G) (p : Mix B G) : 0 ≤ Mix.variance p.d p.z := by
  have e := p.correlation p h bg
  rw [p.second h bg] at e
  linarith

def Small (B : Subthree.Poisson.Window Ω M) (a : Model Ω M) (μ : Measure Ω)
    (T : Test) (R P : ℝ) :=
  ∃ (G : M → ℝ) (p q : Mix B G) (U F U' F' : ℝ),
    Bdd B G ∧ Bid p a μ true T.t T.u U F ∧ Bid q a μ false T.s T.v U' F' ∧
    cost p (a.B true T.t) U F + cost q (a.B false T.s) U' F' +
      R * (Mix.variance p.d p.z + Mix.variance q.d q.z) ≤ P

lemma on_window [IsProbabilityMeasure μ] (hl : Local B a) (hb : Background B a μ)
    (ha : Associated (μ.map (pair a))) (hr : 0 ≤ R) (hlam : 0 ≤ r)
    (hs : Supports (independent (μ.map (pair a))) T A C K R r)
    {P : ℝ} (h : Small B a μ T R P) :
    ENNReal.ofReal (K+A+C) ≤ ENNReal.ofReal P + ∫⁻ w, loss B a T w ∂μ := by
  have := hl.finite
  obtain ⟨g,p,q,u,f,v,k,bg,hp,hq,hc⟩ := h
  have ht := background hb
  have hi := (lower ht bg p q hr hlam hs).trans (Bid.upper hl hb bg ha hp hq)
  have hn := add_nonneg hp.offer.nonneg hq.offer.nonneg
  rw [hp.charged,hq.charged] at hn
  exact (absorb hn (mul_nonneg hr (add_nonneg (variance_nn ht bg p)
    (variance_nn ht bg q))) hi).trans (add_le_add_left (ENNReal.ofReal_mono hc) _)

theorem exclude [IsProbabilityMeasure μ] {D : ℕ → Subthree.Poisson.Window Ω M}
    (he : Exhausts D a μ) (hl : ∀ n, Local (D n) a)
    (hb : ∀ n, Background (D n) a μ ∧ ∀ j, Available μ (D n) a j)
    (ha : Associated (μ.map (pair a))) (hr : 0 ≤ R) (hlam : 0 ≤ r)
    (hs : Supports (independent (μ.map (pair a))) T A C K R r)
    (ht : RationalTest T.t) (ht' : RationalTest T.s)
    {P : ℝ} (hp : 0 ≤ P) (hlt : P < K+A+C)
    (h : ∀ n, Small (D n) a μ T R P) : False := by
  have hu := unperturbed he hl hb ht ht' (le_refl _) (le_refl _)
  apply hlt.not_ge
  apply uniform_limit he (lt_of_le_of_lt hu ENNReal.ofReal_lt_top).ne _ hp
  exact fun n => on_window (hl n) (hb n).1 ha hr hlam hs (h n)

#print axioms exclude
end Heat.Window
