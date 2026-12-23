import Move.Thin
import Move.Fee
import Subthree.Outside
import Subthree.OneRecord
import Subthree.FeeTests
import Subthree.LogInterpolation
import Subthree.BranchBound
import Subthree.Association

/-! A scalar exclusion proved for one pair of sites remains valid at sites with
smaller weights. The replacement of the model leaves every price unchanged. -/
noncomputable section
namespace Move
open Subthree Subthree.Numeric Subthree.Marginal Subthree.Regular
open Subthree.Compare Subthree.Poisson Ramsey Real MeasureTheory Set

/-- Largest strength of a regular test used in the scalar records. -/
def top : ℝ := 44/100

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]

/-- A regular fee below the tariff at the minimum density of a site. -/
def Regulated (a : Model Ω M) (j : Bool) (x : Site) :=
  ∀ t, 0 ≤ t → t ≤ top → a.K j t ≤ Regular.cost x.p.v t

/-- An exclusion which uses only upper bounds for the two fees. -/
def Excluded (x y : Site) : Prop :=
  ∀ {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    (a : Model Ω M) (μ : Measure Ω) [IsProbabilityMeasure μ] (B : ℕ → Window Ω M),
    Regulated a true x → Regulated a false y →
    Within a true x → Within a false y → Laws a μ → Prices a μ →
    Associated (μ.map (pair a)) → Exhausts B a μ → (∀ n, Local (B n) a) →
    (∀ n, Background (B n) a μ ∧ ∀ j, Available μ (B n) a j) → False

def reweigh (a : Model Ω M) (m : Bool → ℝ) : Model Ω M :=
  { a with
    μ := m
    J := fun j t => a.μ j/m j*a.J j t
    K := fun j t => a.μ j/m j*a.K j t }

variable (a : Model Ω M) (m : Bool → ℝ) (hm : ∀ j, 0 < m j)

include hm in
lemma reweigh_cost (z : Mode) : (reweigh a m).cost z = a.cost z := by
  have h (j : Bool) (x : ℝ) : m j*(a.μ j/m j*x) = a.μ j*x := by
    have := (hm j).ne'
    field_simp
  cases z <;> simp only [Model.cost,reweigh,h]

include hm in
lemma reweigh_ordered (j : Bool) (r : ℝ) (k : ℕ) :
    (reweigh a m).ordered j r k = a.ordered j r k := by
  have h := reweigh_cost a m hm (.deleted j r)
  unfold Model.ordered
  simp only [h]
  rfl

include hm in
lemma reweigh_ordinary {μ : Measure Ω} {z : Mode} (h : a.Ordinary μ z) :
    (reweigh a m).Ordinary μ z := by
  unfold Model.Ordinary at h ⊢
  rw [reweigh_cost a m hm]
  exact h

include hm in
lemma reweigh_available {μ : Measure Ω} {B : Window Ω M} {j : Bool}
    (h : Available μ B a j) : Available μ B (reweigh a m) j := by
  intro t
  refine ⟨?_,reweigh_ordinary a m hm (h t).2⟩
  intro k
  rw [reweigh_ordered a m hm]
  exact (h t).1 k

/-- Conditions on a new site, with its cap and smaller weight. -/
structure Carries (x z : Site) : Prop where
  cap : z.D.v ≤ x.D.v
  old : 0 < x.p.v
  old' : x.p.v ≤ 1
  weight : 0 < x.μ.v
  small : z.μ.v ≤ x.μ.v
  low : z.p.v < x.p.v → z.μ.v ≤ rateFactor (odds z.p.v x.p.v) top*x.μ.v

variable {a} {j : Bool} {x z : Site} {d : ℝ}

lemma Carries.regular (h : Carries x z) (w : Within a j z) (hd : z.p.v ≤ d) (hd' : d ≤ 1)
    (hk : a.K j = Regular.cost d) (t : ℝ) (ht : 0 ≤ t) (ht' : t ≤ top) :
    a.μ j/x.μ.v*a.K j t ≤ Regular.cost x.p.v t := by
  have ht1 : t < 1 := ht'.trans_lt (by norm_num [top])
  have h0 : 0 ≤ Regular.cost d t := cost_nn (w.p.trans_le hd) ht ht1
  rw [hk,div_mul_eq_mul_div,div_le_iff₀ h.weight]
  have h1 := (mul_le_mul_of_nonneg_right w.weight h0).trans
    (mul_le_mul_of_nonneg_left (thinning w.p hd ht ht1) z.μ.nn)
  apply h1.trans
  have hz := cost_nn w.p ht ht1
  rcases lt_or_ge z.p.v x.p.v with hl|hl
  · have hs := cost_shrink w.p hl.le h.old' (hl.trans_le h.old') (by norm_num [top]) ht ht'
    have h2 := mul_le_mul_of_nonneg_right (h.low hl) hz
    linarith only [h2,mul_le_mul_of_nonneg_right hs h.weight.le]
  · have hs := thinning h.old hl ht ht1
    linarith only [mul_le_mul_of_nonneg_right h.small hz,mul_le_mul_of_nonneg_left hs h.weight.le]

lemma Carries.within (h : Carries x z) (w : Within a j z) {m : Bool → ℝ} (hm : m j = x.μ.v) :
    Within (reweigh a m) j x := by
  refine ⟨w.hd,w.base.trans h.cap,h.old,h.old',?_,?_,?_⟩
  · change 0 ≤ m j; rw [hm]; exact h.weight.le
  · change m j ≤ x.μ.v; exact hm.le
  · intro t ht ht'
    change m j*(a.μ j/m j*a.J j t) ≤ _
    rw [hm]
    have h0 : x.μ.v*(a.μ j/x.μ.v*a.J j t) = a.μ j*a.J j t := by
      have := h.weight.ne'
      field_simp
    rw [h0]
    apply (w.charge t ht ht').trans
    have hz := J_nn w.p w.top ht ht'
    rcases lt_or_ge z.p.v x.p.v with hl|hl
    · have hz1 := hl.trans_le h.old'
      have hs := J_shrink w.p hl.le h.old' hz1 ht ht'
      have a0 := odds_nn w.p h.old h.old' hz1
      have a1 := odds_le w.p hl.le hz1
      have h2 : rateFactor (odds z.p.v x.p.v) top ≤ odds z.p.v x.p.v :=
        (rate_le_sq a0 a1 (by norm_num [top]) (by norm_num [top])).trans
          (by nlinarith only [a0,a1])
      have h3 := mul_le_mul_of_nonneg_right ((h.low hl).trans
        (mul_le_mul_of_nonneg_right h2 h.weight.le)) hz
      have h4 := mul_le_mul_of_nonneg_right hs h.weight.le
      change odds z.p.v x.p.v*J z.p.v t*x.μ.v ≤ J x.p.v t*x.μ.v at h4
      linarith only [h3,h4]
    · have hs := J_mono h.old hl w.top ht ht'
      linarith only [mul_le_mul_of_nonneg_right h.small hz,mul_le_mul_of_nonneg_left hs h.weight.le]

/-- The assertion about graph limits at two specified sites. -/
def Impossible (x y : Site) : Prop :=
  ∀ {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
    (a : Model Ω M) (μ : Measure Ω) [IsProbabilityMeasure μ]
    (B : ℕ → Window Ω M) (d e : ℝ),
    x.p.v ≤ d → d ≤ 1 → y.p.v ≤ e → e ≤ 1 →
    a.μ true = x.μ.v → a.μ false = y.μ.v →
    a.J true = J d → a.J false = J e →
    a.K true = Regular.cost d → a.K false = Regular.cost e →
    Within a true x → Within a false y → Laws a μ → Prices a μ →
    Associated (μ.map (pair a)) → Exhausts B a μ → (∀ n, Local (B n) a) →
    (∀ n, Background (B n) a μ ∧ ∀ j, Available μ (B n) a j) → False

theorem Excluded.carry {x y x' y' : Site} (h : Excluded x y) (hx : Carries x x')
    (hy : Carries y y') : Impossible x' y' := by
  intro Ω M _ _ a μ _ B d e hd hd' he he' _ _ _ _ hk hl wx wy law fee ha hD hL hB
  let m : Bool → ℝ := fun j => if j then x.μ.v else y.μ.v
  have hm : ∀ j, 0 < m j := by
    intro j; cases j
    · exact hy.weight
    · exact hx.weight
  refine h (reweigh a m) μ B ?_ ?_ (hx.within wx rfl) (hy.within wy rfl) law ?_ ha hD ?_ ?_
  · exact hx.regular wx hd hd' hk
  · exact hy.regular wy he he' hl
  · exact fun j r => reweigh_ordinary a m hm (fee j r)
  · exact fun n => ⟨(hL n).finite,(hL n).pos,(hL n).bdd⟩
  · exact fun n => ⟨(hB n).1,fun j => reweigh_available a m hm ((hB n).2 j)⟩

/-- Rational form of the conditions. -/
def carries (x z : Site) : Bool :=
  z.D.le x.D && x.p.pos && z.p.pos && x.p.lt 1 && x.μ.pos && z.μ.le x.μ &&
  (x.p.le z.p ||
    let a := z.p*(1-x.p)/(x.p*(1-z.p))
    (z.μ*(1-a*scaled 44 100)).le (a*a*scaled 56 100*x.μ))

theorem carries_ok (h : carries x z = true) : Carries x z := by
  simp only [carries,Bool.and_eq_true,Bool.or_eq_true] at h
  obtain ⟨⟨⟨⟨⟨⟨h1,h2⟩,h3⟩,h4⟩,h5⟩,h6⟩,h7⟩ := h
  have hp := Q.pos_ok h2
  have hz := Q.pos_ok h3
  have hp1 : x.p.v < 1 := by simpa using Q.lt_iff.mp h4
  refine ⟨Q.le_iff.mp h1,hp,hp1.le,Q.pos_ok h5,Q.le_iff.mp h6,?_⟩
  intro hl
  rcases h7 with h7|h7
  · exact absurd (Q.le_iff.mp h7) (not_le.mpr hl)
  have hz1 := hl.trans hp1
  have a0 := odds_nn hz hp hp1.le hz1
  have a1 := odds_le hz hl.le hz1
  have ea : (z.p*(1-x.p)/(x.p*(1-z.p))).v = odds z.p.v x.p.v := by
    rw [Q.div,Q.mul,Q.mul,Q.sub (by simpa using hp1.le),Q.sub (by simpa using hz1.le),Q.one]
    rfl
  have h8 := Q.le_iff.mp h7
  have e44 : (scaled 44 100).v = (44/100:ℝ) := by rw [scaled_eq]; norm_num
  have e56 : (scaled 56 100).v = (56/100:ℝ) := by rw [scaled_eq]; norm_num
  have hs : (z.p*(1-x.p)/(x.p*(1-z.p))*scaled 44 100).v ≤ (1:Q).v := by
    rw [Q.mul,ea,e44,Q.one]
    linarith only [a1,a0]
  rw [Q.mul,Q.sub hs] at h8
  simp only [Q.mul,ea,Q.one,e44,e56] at h8
  have hd : 0 < 1-odds z.p.v x.p.v*top := by
    unfold top; linarith only [a1,a0]
  unfold rateFactor
  rw [div_mul_eq_mul_div,le_div_iff₀ hd]
  unfold top
  linarith only [h8]

#print axioms Excluded.carry
#print axioms carries_ok
end Move
