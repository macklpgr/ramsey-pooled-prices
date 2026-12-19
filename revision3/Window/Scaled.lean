import Window.Price

/-! The unheated joint tests reuse the upstream comparison with the bids
multiplied by the same factor as the two caps. -/
namespace Heat.Schedule
open Subthree Subthree.Numeric Subthree.Regular Subthree.Poisson Subthree.Marginal
open Subthree.Compare Ramsey Real MeasureTheory

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Model Ω M}
  {D : ℕ → Subthree.Poisson.Window Ω M} {x y : Site} {k l : Q} {i : Band} {j : Bool}

structure Case (D : ℕ → Subthree.Poisson.Window Ω M) (a : Model Ω M) (μ : Measure Ω)
    (x y : Site) (k l : Q) (i : Band) (j : Bool) where
  red : Column a true x k
  blue : Column a false y l
  law : Laws a μ
  prices : Prices a μ
  assoc : Associated (μ.map (pair a))
  limit : Exhausts D a μ
  localLaw : ∀ n, Local (D n) a
  bg : ∀ n, Background (D n) a μ ∧ ∀ s, Available μ (D n) a s
  order : V (marginal a μ (!j)) ≤ V (marginal a μ j)
  lo : i.L ≤ V (marginal a μ (!j))
  hi : V (marginal a μ (!j)) ≤ i.U

def varianceCap (x y : Site) (k l : Q) (j : Bool) :=
  if j then maxVar x k else maxVar y l

lemma Case.cap (c : Case D a μ x y k l i j) (s : Bool) :
    V (marginal a μ s) ≤ (varianceCap x y k l s).v ∧ (varianceCap x y k l s).v ≤ 5 := by
  cases s
  · exact ⟨c.blue.fee.bound c.law c.prices,c.blue.top⟩
  · exact ⟨c.red.fee.bound c.law c.prices,c.red.top⟩

def raise (s : Side) (g : Q) : Side :=
  {s with u := {s.u with main := s.u.main*g, full := s.u.full*g}}

def joint (t : Trial) (j : Bool) (g : Q) : Duo :=
  let s := t.duo j
  ⟨raise s.x g,raise s.y g,s.d⟩

def value (r : PairRow) := scaled r.value 100000000

def original (x y : Site) (t : Trial) (j : Bool) (g : Q) :=
  let s := joint t j g
  Tariff.test tariff y.p s.x.b.r s.x.K && Tariff.test tariff x.p s.y.b.r s.y.K &&
  s.sum.le (value t.row) &&
  s.ok (x.market y (shift (light t.row j) 200) s.x.K)
    (y.market x (shift (light t.row (!j)) 200) s.y.K)

lemma original_ok {t : Trial} {g : Q} (c : Case D a μ x y k l i j)
    (hr : t.row.Valid) (hb : t.row.band = i)
    (h : original x y t j g = true) : False := by
  simp only [original,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hk,hl⟩,hp⟩,ho⟩ := h
  have h₁ := Within.price (c := (joint t j g).x) c.red.withinSite c.blue.withinSite
    (exp_pos _) (shift_ok (light t.row j) 200) (c.blue.pay _ _ hk)
  have h₂ := Within.price (c := (joint t j g).y) c.blue.withinSite c.red.withinSite
    (exp_pos _) (shift_ok (light t.row (!j)) 200) (c.red.pay _ _ hl)
  obtain ⟨b,hc,hx,hy,hu,hv,he⟩ := (joint t j g).sound h₁ h₂ ho
  have hm : t.row.Matches j b := by
    refine ⟨he.trans_le ?_,?_⟩
    · simpa [value,scaled_eq,PairRow.bound] using Q.le_iff.mp hp
    · change b.t = (firstT t.row j).v at hx
      change b.s = (firstT t.row (!j)).v at hy
      cases j <;> simp only [Bool.false_eq_true,↓reduceIte,hx,hy,hu,hv,
        Bool.not_false,Bool.not_true,firstT,light,scaled_eq,PairRow.t,PairRow.s,PairRow.z,
        Int.cast_neg,Nat.cast_ofNat,true_and]
      all_goals constructor <;> congr 1 <;> ring
  subst i
  exact not_lt_of_ge (hc.independent_bound c.limit c.localLaw c.bg c.assoc)
    (t.row.lower hr j hm c.law c.prices c.order ((c.cap j).1.trans (c.cap j).2) c.lo c.hi)

#print axioms original_ok
end Heat.Schedule
