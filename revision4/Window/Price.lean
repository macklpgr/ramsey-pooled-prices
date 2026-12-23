import Window.Grid
import Move.Site
import Subthree.ScalarBridge
import Subthree.FullRows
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

/-- Drop all strengths above .44, which do not occur in the records. -/
def tariff (i : ℕ) := Peak.Proof.extended i % 10000000000000000 ^ 45

lemma slot_cut (n : ℕ) {j : ℕ} : slot (n % 10000000000000000 ^ 45) j =
    if j < 45 then slot n j else 0 := by
  unfold slot
  split <;> rename_i h
  · obtain ⟨k,hk⟩ : ∃ k, 45 = j+1+k := ⟨45-(j+1),by omega⟩
    rw [hk,pow_add,pow_succ,mul_assoc,Nat.mod_mul_right_div_self,Nat.mod_mul_right_mod]
  · rw [Nat.div_eq_of_lt]
    exact (Nat.mod_lt _ (by positivity)).trans_le (Nat.pow_le_pow_right (by norm_num) (by omega))

theorem valid : Tariff.Valid tariff := by
  intro i hi j hj h
  have e : Tariff.raw tariff i j = if j < 45 then Tariff.raw Peak.Proof.extended i j else 0 :=
    slot_cut _
  have hj' : j < 45 := by
    by_contra hh
    rw [e,ite_eq_right hh] at h
    exact (lt_irrefl _) h
  rw [ite_eq_left hj'] at e
  rw [e] at h
  have hh := Peak.Proof.extended_valid ratesPaid i hi j hj h
  unfold Tariff.point
  rw [e]
  exact hh

lemma small_strength {p t c : Q} (h : Tariff.test tariff p t c = true) : t.v ≤ Move.top := by
  simp only [Tariff.test,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨⟨_,_⟩,hv⟩,_⟩,_⟩,hr⟩,_⟩ := h
  have hj : Tariff.step (t.n*100/t.d) < 45 := by
    by_contra hh
    have e : Tariff.raw tariff (p.n*1000/p.d) (Tariff.step (t.n*100/t.d)) = 0 :=
      (slot_cut _).trans (ite_eq_right hh)
    rw [e] at hv
    exact (lt_irrefl _) hv
  apply (Q.le_iff.mp hr).trans
  change (scaled _ 100).v ≤ _
  rw [scaled_eq]
  unfold Move.top
  have : (Tariff.step (t.n*100/t.d):ℝ) ≤ 44 := by exact_mod_cast (Nat.lt_succ_iff.mp hj)
  linarith only [this]

def quote (p t : Q) :=
  let i := p.n*1000/p.d
  let j := Tariff.step (t.n*100/t.d)
  scaled (Tariff.raw tariff i j) 100000000 * t * t

def maxVar (x : Site) (k : Q) := num 2*x.μ*k

def near (x : Site) (k : Q) :=
  Tariff.test tariff x.p smallTest (k*smallTest*smallTest) && (maxVar x k).le (num 5)

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {a : Model Ω M} {j : Bool} {x y : Site} {k : Q}

structure Column (a : Model Ω M) (j : Bool) (x : Site) (k : Q) : Prop where
  withinSite : Within a j x
  pay : ∀ t c, Tariff.test tariff x.p t c = true → a.K j t.v ≤ c.v
  fee : Fee a j (maxVar x k).v
  top : (maxVar x k).v ≤ 5

lemma column (hx : Within a j x) (hk : Move.Regulated a j x)
    (h : near x k = true) : Column a j x k := by
  obtain ⟨hc,hv⟩ := Bool.and_eq_true_iff.mp h
  have hr := Tariff.request tariff valid hc x.p.v le_rfl hx.top
  refine ⟨hx,?_,?_,by simpa using Q.le_iff.mp hv⟩
  · intro t c he
    exact (hk _ t.nn (small_strength he)).trans
      (Tariff.request tariff valid he x.p.v le_rfl hx.top)
  · have hs := small_strength hc
    have t0 : 0 < smallTest.v := by norm_num [smallTest,scaled_eq]
    have ht2 : 0 < smallTest.v^2 := by positivity
    refine ⟨x.μ.v*(k*smallTest*smallTest).v/smallTest.v^2,
      ⟨div_nonneg (mul_nonneg x.μ.nn (Q.nn _)) ht2.le,smallTest.v,t0,?_⟩,?_⟩
    · intro r hr'
      have hp := (rational_range r).1
      have h₀ := hk _ hp (hr'.trans hs)
      have h₁ := scales x.p.v hx.p hx.top _ t0 (hs.trans_lt (by norm_num [Move.top])) _ hp hr'
      have h₂ := h₀.trans (h₁.trans (mul_le_mul_of_nonneg_right
        (div_le_div_of_nonneg_right hr ht2.le) (sq_nonneg _)))
      exact (mul_le_mul_of_nonneg_left h₂ hx.μn).trans
        ((mul_le_mul_of_nonneg_right hx.weight (mul_nonneg
          (div_nonneg (Q.nn _) ht2.le) (sq_nonneg _))).trans_eq (by ring))
    · unfold maxVar
      simp only [Q.mul,Q.num_v,Nat.cast_ofNat]
      have := t0.ne'
      exact le_of_eq (by field_simp)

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
