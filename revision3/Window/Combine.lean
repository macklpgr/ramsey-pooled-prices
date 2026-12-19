import Window.Exclude
import Window.Regular

/-! Either orientation of a heated Fourier row. The price tables only need
to give deterministic window bounds at the displayed rates. -/
noncomputable section
namespace Heat.Normal
open Heat.Split Heat.Window Subthree.Poisson Subthree.Compare Subthree.Marginal
open Ramsey Real MeasureTheory
open scoped ENNReal

def Matches (T : Test) (r : PairRow) (j : Bool) (g : ℝ) :=
  if j then T.t = r.t ∧ T.s = r.s ∧ T.u = g*exp (-r.z/2) ∧ T.v = exp (r.z/2)
  else T.s = r.t ∧ T.t = r.s ∧ T.v = g*exp (-r.z/2) ∧ T.u = exp (r.z/2)

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Model Ω M}
  {D : ℕ → Subthree.Poisson.Window Ω M}
  {T : Test} {r : PairRow} {j : Bool} {g R l : ℝ}

lemma oriented (a : Model Ω M) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (hm : Matches T r j g) (x y : ℝ) :
    (∫⁻ z, price T x y z ∂independent (μ.map (pair a))) =
      ∫⁻ z, pay r (g*(if j then x else y)) (if j then y else x) z
        ∂(marginal a μ j).prod (marginal a μ (!j)) := by
  have := marginal_prob (μ := μ) a true
  have := marginal_prob (μ := μ) a false
  rw [product_law]
  cases j
  · simp only [Bool.not_false,Bool.false_eq_true,↓reduceIte]
    have hp : Measurable (pay r (g*y) x) := by unfold pay A C; fun_prop
    rw [← Measure.prod_swap (μ := marginal a μ true) (ν := marginal a μ false),
      lintegral_map hp measurable_swap]
    obtain ⟨hs,ht,hv,hu⟩ := (show T.s = r.t ∧ T.t = r.s ∧ T.v = g*exp (-r.z/2) ∧
      T.u = exp (r.z/2) from hm)
    apply lintegral_congr
    intro z
    unfold price pay Test.red Test.blue A C
    rw [min_comm,ht,hs,hv,hu]
    simp only [Prod.fst_swap,Prod.snd_swap,sub_eq_add_neg,exp_add,neg_div,exp_neg]
    ring_nf
  · obtain ⟨ht,hs,hu,hv⟩ := (show T.t = r.t ∧ T.s = r.s ∧ T.u = g*exp (-r.z/2) ∧
      T.v = exp (r.z/2) from hm)
    apply lintegral_congr
    intro z
    unfold price pay Test.red Test.blue A C
    simp only [ht,hs,hu,hv,↓reduceIte,sub_eq_add_neg,exp_add,neg_div,exp_neg]
    ring_nf

def rate (R g : ℝ) := R*g^2

def floorValue (r : PairRow) (R g l : ℝ) :=
  r.bound+(g-1)*l-R*(g-1)^2

lemma regular_support (hm : Matches T r j g) (hr : 0 ≤ R) (hg : 1 ≤ g)
    (hs : Pass (costs r ((marginal a μ j).prod (marginal a μ (!j)))) r.bound R l) :
    ∃ α β K L : ℝ, 0 ≤ L ∧ K+α+β = floorValue r R g l ∧
      Supports (independent (μ.map (pair a))) T α β K (rate R g) L := by
  let m := g*l-2*R*g*(g-1)
  let n := r.bound-l+1.75*R*(g-1)
  let K := floorValue r R g l - m - n
  have gp : 0 < g := lt_of_lt_of_le zero_lt_one hg
  refine ⟨if j then m else n,if j then n else m,K,1.75/g,by positivity,?_,?_⟩
  · unfold K; cases j <;> simp; ring
  intro x y hx hy
  rw [oriented a μ hm]
  let X := if j then x else y
  let Y := if j then y else x
  have hp : 0 < X := by unfold X; split <;> assumption
  have hq : 0 < Y := by unfold Y; split <;> assumption
  by_cases hf : (∫⁻ z, pay r (g*X) Y z ∂(marginal a μ j).prod (marginal a μ (!j))) = ∞
  · exact le_top.trans hf.ge
  obtain ⟨c,hc,eq⟩ := contact (mul_pos gp hp) hq hf
  apply le_trans _ eq.ge
  apply ENNReal.ofReal_mono
  apply le_trans _ (hs c hc _ _ (mul_pos gp hp) hq)
  have e : correction (if j then m else n) (if j then n else m) K
      (rate R g) (1.75/g) x y =
      g*X*l+Y*(r.bound-l)-R*tax (g*X) Y-R*(g^2-1)*(Y-1)^2 := by
    unfold correction K floorValue m n rate tax X Y
    cases j <;> simp only [Bool.false_eq_true,↓reduceIte] <;> field_simp <;> ring
  rw [e]
  exact sub_le_self _ (mul_nonneg (mul_nonneg hr (by nlinarith)) (sq_nonneg _))

structure Context (D : ℕ → Subthree.Poisson.Window Ω M) (a : Model Ω M)
    (μ : Measure Ω) (r : PairRow) (j : Bool) where
  he : Exhausts D a μ
  hl : ∀ n, Local (D n) a
  hb : ∀ n, Background (D n) a μ ∧ ∀ k, Available μ (D n) a k
  ha : Associated (μ.map (pair a))
  data : Inputs r (marginal a μ j) (marginal a μ (!j))

def Certified (D : ℕ → Subthree.Poisson.Window Ω M) (a : Model Ω M) (μ : Measure Ω)
    (r : PairRow) (j : Bool) (R g L : ℝ) :=
  ∃ (T : Test) (P : ℝ), Matches T r j g ∧ RationalTest T.t ∧ RationalTest T.s ∧
    0 ≤ P ∧ P < floorValue r R g L ∧ ∀ n, Small (D n) a μ T (rate R g) P

lemma apply_pass (h : Context D a μ r j) (hr : 0 ≤ R) (hg : 1 ≤ g) {L : ℝ} (hl : L ≤ l)
    (hs : Pass (costs r ((marginal a μ j).prod (marginal a μ (!j)))) r.bound R l)
    (hc : Certified D a μ r j R g L) : False := by
  obtain ⟨T,P,hm,ht,ht',hp,hp',hc⟩ := hc
  obtain ⟨α,β,K,q,hq,he,hu⟩ := regular_support hm hr hg hs
  refine Heat.Window.exclude h.he h.hl h.hb h.ha
    (show 0 ≤ rate R g by unfold rate; positivity) hq hu ht ht' hp ?_ hc
  rw [he]
  unfold floorValue at *
  linarith only [hp',mul_le_mul_of_nonneg_left hl (sub_nonneg.mpr hg)]

theorem large_rate (h : Context D a μ r j) (hv : r.bound ≤ 0.9) (hs : r.s ≤ 0.3)
    (hc : Certified D a μ r j 3.15 1 0) : False := by
  have := marginal_prob (μ := μ) a j
  have := marginal_prob (μ := μ) a (!j)
  obtain ⟨hp,ht⟩ := ready h.data
  have hn : 0 ≤ r.s := by unfold PairRow.s; positivity
  obtain ⟨l,hl,hpass⟩ := Heat.Split.global hp (tests ht hn hs)
    (by unfold PairRow.bound; positivity) hv hn hs
  exact apply_pass h (by norm_num) le_rfl hl.1 hpass hc

theorem paired_rate (h : Context D a μ r j) (hv : 0.56 ≤ r.bound) (hv' : r.bound ≤ 0.89)
    (hs : r.s ≤ 0.26) (hc : Certified D a μ r j 2 1 0)
    (hd : Certified D a μ r j 3.15 1.011 0.56) : False := by
  have := marginal_prob (μ := μ) a j
  have := marginal_prob (μ := μ) a (!j)
  obtain ⟨hp,ht⟩ := ready h.data
  have hn : 0 ≤ r.s := by unfold PairRow.s; positivity
  rcases two_rates hp (tests ht hn (by linarith)) hv hv' hn hs with
    ⟨l,hl,hpass⟩|⟨l,hl,hpass⟩
  · exact apply_pass h (by norm_num) le_rfl hl.1 hpass hc
  exact apply_pass h (by norm_num) (by norm_num) hl.1 hpass hd

#print axioms large_rate
#print axioms paired_rate
end Heat.Normal
