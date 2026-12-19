import Window.Normal

/-! Integrate the two assignments against a Gaussian divided at one cut. -/
noncomputable section
namespace Heat.Normal
open MeasureTheory ProbabilityTheory Real Set Heat.Split
open scoped ENNReal

def weight (t : ℝ) (z : ℝ) := exp (t*z)

lemma wt (t : ℝ) : Integrable (weight t) law :=
  integrable_exp_mul_gaussianReal t

lemma total (t : ℝ) : (∫ z, weight t z ∂law) = exp (t^2/2) := by
  simpa [mgf,weight,law] using congrFun (mgf_id_gaussianReal (μ := 0) (v := 1)) t

lemma part (t c : ℝ) :
    (∫ z in Iic c, weight t z ∂law) = exp (t^2/2) * Φ (c-t) := by
  have hh : (gaussianReal t 1).real (Iic c) = Φ (c-t) := by
    have e : law.map (fun z => z+t) = gaussianReal t 1 := by
      simpa [law] using (gaussianReal_map_add_const (μ := 0) (v := 1) t)
    rw [← e,Measure.real,Measure.map_apply (by fun_prop) measurableSet_Iic]
    unfold Φ Measure.real
    congr 2
    ext x
    simp [le_sub_iff_add_le]
  have ep (x : ℝ) : gaussianPDFReal 0 1 x*weight t x =
      exp (t^2/2)*gaussianPDFReal t 1 x := by
    simp only [gaussianPDFReal,weight,NNReal.coe_one,mul_one,sub_zero]
    rw [mul_assoc,← exp_add,mul_left_comm (exp _),← exp_add]
    congr 2
    ring
  rw [← hh,Measure.real,gaussianReal_apply_eq_integral _ one_ne_zero,
    ENNReal.toReal_ofReal (integral_nonneg (gaussianPDFReal_nonneg t 1)),
    ← integral_const_mul,← integral_indicator measurableSet_Iic,
    ← integral_indicator measurableSet_Iic,integral_gaussianReal_eq_integral_smul one_ne_zero]
  apply integral_congr_ae
  filter_upwards with z
  by_cases hz : z ∈ Iic c <;> simp [hz,ep]

lemma other (t c : ℝ) :
    (∫ z in (Iic c)ᶜ, weight t z ∂law) = exp (t^2/2)*(1-Φ (c-t)) := by
  have h := integral_add_compl (s := Iic c) measurableSet_Iic (wt t)
  rw [part,total] at h
  linarith

def bill (s t : ℝ) (a : ℝ × ℝ) (z : ℝ) := weight t z * a.1 + weight (s*t) z * a.2

def pick (s t c : ℝ) (a b : ℝ × ℝ) (z : ℝ) :=
  if z ≤ c then bill s t b z else bill s t a z

lemma bill_int (s t : ℝ) (a : ℝ × ℝ) : Integrable (bill s t a) law :=
  ((wt t).mul_const _).add ((wt (s*t)).mul_const _)

lemma pick_int (s t c : ℝ) (a b : ℝ × ℝ) : Integrable (pick s t c a b) law :=
  by
    have eq : pick s t c a b = (Iic c).indicator (bill s t b) +
        (Iic c)ᶜ.indicator (bill s t a) := by
      funext z
      by_cases hz : z ≤ c <;> simp [pick,Set.indicator,hz]
    rw [eq]
    exact ((bill_int s t b).indicator measurableSet_Iic).add
      ((bill_int s t a).indicator measurableSet_Iic.compl)

lemma charge (s t c : ℝ) (a b : ℝ × ℝ) :
    (∫ z, pick s t c a b z ∂law) =
    exp (t^2/2)*((1-Φ (c-t))*a.1+Φ (c-t)*b.1) +
    exp (Fee s t)*((1-Φ (c-s*t))*a.2+Φ (c-s*t)*b.2) := by
  have ha : EqOn (pick s t c a b) (bill s t a) (Iic c)ᶜ := fun z hz =>
    ite_eq_right (show ¬ z ≤ c from hz)
  have hb : EqOn (pick s t c a b) (bill s t b) (Iic c) := fun z hz =>
    ite_eq_left (show z ≤ c from hz)
  rw [← integral_add_compl (s := Iic c) measurableSet_Iic (pick_int s t c a b),
    setIntegral_congr_fun measurableSet_Iic hb,setIntegral_congr_fun measurableSet_Iic.compl ha]
  unfold bill Fee
  rw [integral_add ((wt t).mul_const _).restrict ((wt (s*t)).mul_const _).restrict,
    integral_add ((wt t).mul_const _).restrict ((wt (s*t)).mul_const _).restrict]
  simp_rw [integral_mul_const,part,other]
  ring

def Hot (P : Set (ℝ × ℝ)) (V s : ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 0.316 → ∀ a ∈ P, ∀ b ∈ P, ∀ c : ℝ,
    V ≤ ∫ z, pick s t c a b z ∂law

theorem tests {P : Set (ℝ × ℝ)} {V s : ℝ} (h : Hot P V s) (hs : 0 ≤ s) (hs' : s ≤ 0.3) :
    Tests P V s := by
  intro t ht ht' a ha b hb
  have hz : 0 ≤ (1-s)*t := mul_nonneg (by linarith) ht.le
  have hu : (1-s)*t ≤ 1 := by nlinarith
  obtain ⟨hm,hn⟩ := shift hz hu
  refine ⟨1-Φ 0.5,Φ 0.5-Φ (0.5-(1-s)*t),tail.1,tail.2,by linarith,by linarith,?_,?_⟩
  · have he := h t ht ht' a ha b hb (0.5+s*t)
    rw [charge,show 0.5+s*t-t = 0.5-(1-s)*t by ring,add_sub_cancel_right] at he
    have hw : exp (t^2/2)*exp (-Fee s t)*exp (-Pred s t) = 1 := by
      rw [← exp_add,← exp_add,show t^2/2 + -Fee s t + -Pred s t = 0 by unfold Fee Pred; ring,exp_zero]
    have hv : exp (Fee s t)*exp (-Fee s t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    apply (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right he
      (exp_pos (-Fee s t)).le) (exp_pos (-Pred s t)).le).trans_eq
    linear_combination ((1-Φ (0.5-(1-s)*t))*a.1+Φ (0.5-(1-s)*t)*b.1)*hw +
      (((1-Φ 0.5)*a.2+Φ 0.5*b.2)*exp (-Pred s t))*hv
  · have he := h t ht ht' a ha b hb (-0.5+t)
    rw [charge,show -0.5+t-s*t = -(0.5-(1-s)*t) by ring,add_sub_cancel_right,
      symm 0.5,symm (0.5-(1-s)*t)] at he
    have hw : exp (t^2/2)*exp (-Fee s t) = exp (Pred s t) := by
      rw [← exp_add]; congr 1; unfold Pred Fee; ring
    have hv : exp (Fee s t)*exp (-Fee s t) = 1 := by rw [← exp_add,add_neg_cancel,exp_zero]
    apply (mul_le_mul_of_nonneg_right he (exp_pos (-Fee s t)).le).trans_eq
    linear_combination (Φ 0.5*a.1+(1-Φ 0.5)*b.1)*hw +
      (Φ (0.5-(1-s)*t)*a.2+(1-Φ (0.5-(1-s)*t))*b.2)*hv

#print axioms tests
end Heat.Normal
