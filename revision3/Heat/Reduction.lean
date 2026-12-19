import Heat.Final

/-! Isolate a scalar obstruction on one fibre of a represented lift.
    The remaining input mentions no graph, run, plan or Ramsey number. -/
noncomputable section
namespace Heat.Scalar
open Subthree Subthree.Numeric Subthree.Marginal Ramsey
open Subthree.Compare Subthree.Poisson Real MeasureTheory

structure Caps where
  red : Numeric.Limit
  blue : Numeric.Limit

def Caps.left (z : Caps) (b : Grid.Span) : Site :=
  ⟨fix (min b.lo.p b.hi.p),1/fix b.o.w,z.red.D⟩

def Caps.right (z : Caps) (b : Grid.Span) : Site :=
  ⟨fix (min b.lo.q b.hi.q),fix b.o.u/fix b.o.w,z.blue.D⟩

def Caps.ok (z : Caps) (b : Grid.Span) :=
  (z.left b).p.pos && (z.right b).p.pos &&
  z.red.ok (fix b.o.w) 1 (fix b.lo.p) (fix b.hi.p) (fix b.lo.rates.a) (fix b.hi.rates.a) &&
  z.blue.ok (fix b.o.w) (fix b.o.u) (fix b.lo.q) (fix b.hi.q) (fix b.lo.rates.c) (fix b.hi.rates.c)

/-- A purely probabilistic assertion for two specified sites. -/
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

theorem admissible {s : Setting} (P : Subthree.Plan s) {b : Grid.Span} {z : Caps}
    (ho : Grid.Linked b.o s) {u : ℝ} (hu : 0 ≤ u) (hv : u ≤ 1)
    (hi : Grid.Interpolates P b.lo b.hi u) (h : z.ok b = true)
    (gap : Impossible (z.left b) (z.right b)) : P.Admissible := by
  by_contra hbad
  obtain ⟨r⟩ := of_failure hbad
  obtain ⟨L,hL,hk⟩ := r.has_limit.lift
  obtain ⟨v,hwnd,hs,d,hq⟩ := L.select_windows hL.toExtracted hL.noise
  obtain ⟨law⟩ := hL.spectra v hwnd
  let _ := hwnd.2.2.1
  have hc := hL.calibration
  simp only [Caps.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hp,hb⟩,ha⟩,he⟩ := h
  have hw : (fix b.o.w).v = s.w := ho.w.symm
  have hU : (fix b.o.u).v = s.u := ho.u.symm
  have hr := hi.p.symm.le.trans r.hd₁.1
  have ht := hi.q.symm.le.trans r.hd₂.1
  have pl : (z.left b).p.v ≤ r.d₁ := min_density hu hv hr
  have pr : (z.right b).p.v ≤ r.d₂ := min_density hu hv ht
  have ml : L.a.μ true = (z.left b).μ.v := by
    change L.a.μ true = (1/fix b.o.w).v
    rw [hc.first,Q.div,Q.one,hw]
  have mr : L.a.μ false = (z.right b).μ.v := by
    change L.a.μ false = (fix b.o.u/fix b.o.w).v
    rw [hc.second,Q.div,hU,hw]
  have hx : Within L.a true (z.left b) := by
    apply within_of_density (Q.pos_ok hp) pl r.hd₁.2 _ _ ml hc.J₁
    · rw [hc.red]; exact exp_pos _
    · have e := Limit.bound ha (hw.symm ▸ s.hw) hu hv hr
      rw [hw,Q.one,one_mul,Q.fix_v b.lo.rates.a,Q.fix_v b.hi.rates.a,← hi.a] at e
      rw [hc.red]; exact e
  have hy : Within L.a false (z.right b) := by
    apply within_of_density (Q.pos_ok hb) pr r.hd₂.2 _ _ mr hc.J₂
    · rw [hc.blue]; exact exp_pos _
    · have e := Limit.bound he (hw.symm ▸ s.hw) hu hv ht
      rw [hw,hU,Q.fix_v b.lo.rates.c,Q.fix_v b.hi.rates.c,← hi.c] at e
      rw [hc.blue]; exact e
  exact gap L.a (L.law v) d.B r.d₁ r.d₂ pl r.hd₁.2 pr r.hd₂.2 ml mr hc.J₁ hc.J₂
    hk.red hk.blue hx hy law hs hwnd.2.2.2 d.limit d.bounded hq

def prices : List Grid.Span → List Caps → Bool
  | [], [] => true
  | b :: bs, z :: zs => z.ok b && prices bs zs
  | _, _ => false

def gaps : List Grid.Span → List Caps → Prop
  | [], [] => True
  | b :: bs, z :: zs => Impossible (z.left b) (z.right b) ∧ gaps bs zs
  | _, _ => False

theorem lookup {b : Grid.Span} {bs : List Grid.Span} {zs : List Caps}
    (ok : prices bs zs = true) (h : gaps bs zs) (hb : b ∈ bs) :
    ∃ z : Caps, z.ok b = true ∧ Impossible (z.left b) (z.right b) := by
  induction bs generalizing zs with
  | nil => simp at hb
  | cons v vs ih =>
    cases zs with
    | nil => simp [prices] at ok
    | cons z zs =>
      simp only [prices,Bool.and_eq_true] at ok
      rw [gaps] at h
      rcases List.mem_cons.mp hb with rfl|hr
      · exact ⟨z,ok.1,h.1⟩
      · exact ih ok.2 h.2 hr

theorem upgrade {zs : List Caps} (ok : prices Proof.upgraded zs = true)
    (h : gaps Proof.upgraded zs) : Proof.Upgrades := by
  intro s P b hb ho u hu hv hi
  obtain ⟨z,hz,hg⟩ := lookup ok h hb
  exact admissible P ho hu hv hi hz hg

#print axioms Heat.Scalar.upgrade
end Heat.Scalar
