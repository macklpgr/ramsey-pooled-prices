import Window.Pairing

/-! A common reference intensity cancels the linear terms in both
the variance and the cross moment. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M} {G : M → ℝ}

structure Mix (B : Subthree.Poisson.Window Ω M) (G : M → ℝ) where
  x : M → ℝ
  y : M → ℝ
  d : ℝ
  bx : Bdd B x
  byy : Bdd B y
  hd : 0 < d
  top : d ≤ 1
  balance : ∀ i, (1-d)*exp (x i) + d*exp (y i) = exp (G i)

namespace Mix
variable (p q : Mix B G)
def k := (1-p.d)/p.d
def Q (w : Ω) := (1-p.d)*lr B G p.x w + p.d*lr B G p.y w
def z := cov B G p.x p.x / 2
lemma nn (w : Ω) : 0 ≤ p.Q w :=
  add_nonneg (mul_nonneg (sub_nonneg.mpr p.top) (lr_pos ..).le)
    (mul_nonneg p.hd.le (lr_pos ..).le)

lemma z_nn : 0 ≤ p.z := by
  apply div_nonneg _ (by norm_num)
  apply integral_nonneg
  intro i
  simp only [Pi.zero_apply]
  rw [mul_assoc,← sq]
  positivity

lemma relative (i : M) :
    exp (p.y i - G i) - 1 = -p.k * (exp (p.x i - G i) - 1) := by
  have hp := p.hd
  rw [exp_sub,exp_sub,k]
  field_simp
  linarith only [p.balance i]

lemma cov_left (X : M → ℝ) : cov B G p.y X = -p.k * cov B G p.x X := by
  unfold cov
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with i
  rw [p.relative]; ring

lemma cov_right (X : M → ℝ) : cov B G X p.y = -p.k * cov B G X p.x := by
  unfold cov
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with i
  rw [p.relative]; ring

variable [IsProbabilityMeasure μ] (h : Transform B μ) (bg : Bdd B G)
include h bg

lemma mean : Integrable p.Q (change B μ G) ∧ (∫ w, p.Q w ∂change B μ G) = 1 := by
  obtain ⟨iu,hu⟩ := lr_mean h bg p.bx
  obtain ⟨iv,hv⟩ := lr_mean h bg p.byy
  refine ⟨(iu.const_mul _).add (iv.const_mul _),?_⟩
  unfold Q
  rw [integral_add (iu.const_mul _) (iv.const_mul _),integral_const_mul,integral_const_mul,hu,hv]
  ring

variable [IsFiniteMeasure B.intensity]
lemma half {X : M → ℝ} (bx : Bdd B X) :
    Integrable (fun w => p.Q w * lr B G X w) (change B μ G) ∧
    (∫ w, p.Q w * lr B G X w ∂change B μ G) =
      (1-p.d)*exp (cov B G p.x X) + p.d*exp (-p.k*cov B G p.x X) := by
  obtain ⟨iu,hu⟩ := pairing h bg p.bx bx
  obtain ⟨iv,hv⟩ := pairing h bg p.byy bx
  simp only [Q,add_mul,mul_assoc]
  refine ⟨(iu.const_mul _).add (iv.const_mul _),?_⟩
  rw [integral_add (iu.const_mul _) (iv.const_mul _),integral_const_mul,integral_const_mul,
    hu,hv,p.cov_left]

def kernel (x : ℝ) :=
  (1-q.d)*((1-p.d)*exp x + p.d*exp (-p.k*x)) +
    q.d*((1-p.d)*exp (-q.k*x) + p.d*exp (-p.k*(-q.k*x)))

theorem product :
    Integrable (fun w => p.Q w*q.Q w) (change B μ G) ∧
    (∫ w, p.Q w*q.Q w ∂change B μ G) = p.kernel q (cov B G p.x q.x) := by
  obtain ⟨iu,hu⟩ := p.half h bg q.bx
  obtain ⟨iv,hv⟩ := p.half h bg q.byy
  have e (w : Ω) : p.Q w*q.Q w =
      (1-q.d)*(p.Q w*lr B G q.x w) + q.d*(p.Q w*lr B G q.y w) := by
    unfold Q; ring
  simp_rw [e]
  refine ⟨(iu.const_mul _).add (iv.const_mul _),?_⟩
  rw [integral_add (iu.const_mul _) (iv.const_mul _),integral_const_mul,integral_const_mul,
    hu,hv,q.cov_right]
  rfl

omit h bg [IsProbabilityMeasure μ] [IsFiniteMeasure B.intensity] in
lemma lower (x : ℝ) : 1 ≤ (1-p.d)*exp x + p.d*exp (-p.k*x) := by
  have e : p.d*p.k = 1-p.d := mul_div_cancel₀ _ p.hd.ne'
  have h1 := mul_le_mul_of_nonneg_left (add_one_le_exp x) (sub_nonneg.mpr p.top)
  have h2 := mul_le_mul_of_nonneg_left (add_one_le_exp (-p.k*x)) p.hd.le
  linarith only [h1,h2,congrArg (fun t => t*x) e]

theorem correlation : 1 ≤ ∫ w, p.Q w*q.Q w ∂change B μ G := by
  rw [(p.product q h bg).2,kernel]
  linarith only [mul_le_mul_of_nonneg_left (p.lower (cov B G p.x q.x)) (sub_nonneg.mpr q.top),
    mul_le_mul_of_nonneg_left (p.lower (-q.k*cov B G p.x q.x)) q.hd.le]

def variance (d z : ℝ) :=
  let k := (1-d)/d
  (1-d)^2*exp (2*z)+2*d*(1-d)*exp (-2*k*z)+d^2*exp (2*k^2*z)-1

theorem second :
    (∫ w, p.Q w*p.Q w ∂change B μ G) = 1+variance p.d p.z := by
  rw [(p.product p h bg).2]
  unfold kernel variance k z
  ring_nf

end Mix
#print axioms Mix.correlation
#print axioms Mix.second
end Heat.Window
