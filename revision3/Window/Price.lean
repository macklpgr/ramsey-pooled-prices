import Window.Grid
import Heat.Inputs
import Peak.Tariff

/-! The tariff comparison and the two window prices. -/
namespace Heat.Schedule
open Subthree Subthree.Numeric Subthree.Regular Subthree.Poisson Subthree.Marginal
open Ramsey Real MeasureTheory Set
theorem ratesPaid : Tariff.Valid rates := by
  · intro i hi j hj hz
    have ip : 0 < i := by
      by_contra! bad
      have e : i = 0 := by omega
      rw [e,Tariff.raw,show rates 0 = 0 by rfl,slot] at hz
      simp at hz
    by_cases jp : j = 0
    · subst j
      unfold Point.Paid
      change cost _ (scaled 0 100).v ≤ _
      rw [scaled_eq,Nat.cast_zero,zero_div]
      exact at_zero _
    refine Point.paid_of_tests gaussian_balls _ ?_ ?_ (scalar_tests.1 i hi j hj hz)
    · change (scaled i 1000).v ∈ Ioo (0:ℝ) 1
      rw [scaled_eq]
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hi)⟩
    · change (scaled j 100).v ∈ Ioo (0:ℝ) 1
      rw [scaled_eq]
      have jp' := Nat.pos_of_ne_zero jp
      exact ⟨by positivity, (div_lt_one (by positivity)).mpr (by exact_mod_cast hj)⟩

abbrev tariff := Peak.Proof.extended

theorem valid : Tariff.Valid tariff := Peak.Proof.extended_valid ratesPaid

def quote (p t : Q) :=
  let i := p.n*1000/p.d
  let j := Tariff.step (t.n*100/t.d)
  scaled (Tariff.raw tariff i j) 100000000 * t * t

def maxVar (x : Site) (k : Q) := num 2*x.μ*k

def near (x : Site) (k : Q) :=
  Tariff.test tariff x.p smallTest (k*smallTest*smallTest) && (maxVar x k).le (num 5)

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {j : Bool} {x y : Site} {d : ℝ} {k : Q}

structure Column (a : Model Ω M) (j : Bool) (x : Site) (k : Q) : Prop where
  withinSite : Within a j x
  pay : ∀ t c, Tariff.test tariff x.p t c = true → a.K j t.v ≤ c.v
  fee : Fee a j (maxVar x k).v
  top : (maxVar x k).v ≤ 5

lemma column (hx : Within a j x) (hd : x.p.v ≤ d) (hu : d ≤ 1)
    (hk : a.K j = cost d) (h : near x k = true) : Column a j x k := by
  obtain ⟨hc,hv⟩ := Bool.and_eq_true_iff.mp h
  refine ⟨hx,?_,?_,by simpa using Q.le_iff.mp hv⟩
  · intro t c he
    rw [hk]
    exact Tariff.request tariff valid he d hd hu
  · apply Request.fee (Tariff.request tariff valid hc) scales hx hd hu hk
      (by norm_num [smallTest,scaled_eq]) (by norm_num [smallTest,scaled_eq])
    norm_num only [maxVar,Q.mul,Q.num_v,Nat.cast_ofNat]
    exact le_of_eq (by ring)

def price (x y : Site) (l : Logs) (t g U F : Q) (z : ℤ) :=
  let K := quote y.p t
  let w := g*shift z 200*x.D
  t.lt 1 && Tariff.test tariff y.p t K && l.accept y.p t &&
    (w*(y.μ*K).ehi).le U && (w*(y.μ*l.upper y.p t).ehi).le F

lemma price_ok {l : Logs} {t g U F : Q} {z : ℤ}
    (hx : Within a j x) (hy : Column a (!j) y k) (hg : 0 < g.v)
    (h : price x y l t g U F z = true) :
    RationalTest t.v ∧ g.v*exp ((z:ℝ)/200)*a.cost (.mixed j t.v) ≤ U.v ∧
    g.v*exp ((z:ℝ)/200)*a.cost (.deleted j t.v) ≤ F.v := by
  simp only [price,Bool.and_eq_true,Q.lt_iff,Q.one] at h
  obtain ⟨⟨⟨⟨ht,hk⟩,hl⟩,hu⟩,hf⟩ := h
  have hw : g.v*exp ((z:ℝ)/200) ≤ (g*shift z 200).v := by
    rw [Q.mul]
    exact mul_le_mul_of_nonneg_left (by simpa using shift_ok z 200) hg.le
  let c : Side := ⟨⟨t,t,t,1,1,1⟩,⟨U,F,l,l⟩,quote y.p t⟩
  have he := Within.price (c := c) hx hy.withinSite (mul_pos hg (exp_pos _)) hw (hy.pay _ _ hk)
  exact ⟨⟨t.test ht,(t.cast_test ht).symm⟩,
    Bid.price he (y := y.μ*quote y.p t) (by rw [Q.mul]; exact he.regular) hu,
    Bid.price he (Bid.upper he hl ht) hf⟩

#print axioms price_ok
#print axioms column
end Heat.Schedule
