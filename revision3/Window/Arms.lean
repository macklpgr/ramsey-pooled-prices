import Window.Masses

/-! Consistent choice of fractions and the compensated price estimate. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory Filter
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M} {a : Model Ω M}
  {x b y c G : M → ℝ} {U F V H R m ρ L K P : ℝ}

def expense (U F R ρ d z : ℝ) :=
  (F-U)*d + R*Mix.variance d z - ρ*z

structure Arm (U F R ρ m L : ℝ) where
  pick : ℝ →o UnitI
  pos : ∀ z, 0 < (pick z).val
  charge : ∀ z, 0 ≤ z → z ≤ m → expense U F R ρ (pick z).val z ≤ L

structure Bank (U F V H R P : ℝ) where
  m : ℝ
  ρ : ℝ
  L : ℝ
  K : ℝ
  hm : 0 < m
  top : m ≤ 1
  hu : 0 ≤ U
  hf : U ≤ F
  hv : 0 ≤ V
  hh : V ≤ H
  dep : 0 ≤ ρ
  red : ρ ≤ U*(1-m/2)
  blue : ρ ≤ V*(1-m/2)
  first : Arm U F R ρ m L
  second : Arm V H R ρ m K
  large₁ : F*exp (-m)+H ≤ P
  large₂ : F+H*exp (-m) ≤ P
  small : U+V+L+K ≤ P

lemma big (h : Bank U F V H R P) {s t : ℝ} (hs : 0 ≤ s) (ht : 0 ≤ t)
    (hl : h.m ≤ s+t) : F*exp (-s)+H*exp (-t) ≤ P := by
  have h1 := exp_le_one_iff.mpr (neg_nonpos.mpr hs)
  have h2 := exp_le_one_iff.mpr (neg_nonpos.mpr ht)
  have h3 := exp_le_exp.mpr (neg_le_neg hl)
  rw [neg_add,exp_add] at h3
  have he : exp (-s)+exp (-t) ≤ 1+exp (-h.m) := by nlinarith
  cases le_total F H with
  | inl e =>
    linarith only [mul_le_mul_of_nonneg_left he (h.hu.trans h.hf),
      mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h2),h.large₁]
  | inr e =>
    linarith only [mul_le_mul_of_nonneg_left he (h.hv.trans h.hh),
      mul_nonneg (sub_nonneg.mpr e) (sub_nonneg.mpr h1),h.large₂]

lemma saving {s : ℝ} (hs : 0 ≤ s) (ht : s ≤ m) (hu : 0 ≤ U)
    (hρ : ρ ≤ U*(1-m/2)) : U*exp (-s) ≤ U-ρ*s := by
  linarith only [mul_le_mul_of_nonneg_left (Marks.exp_neg hs) hu,
    mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right ht hs) hu,
    mul_le_mul_of_nonneg_right hρ hs]

lemma arm_charge (p : Mix B G)
    (hm : m ≤ 1) (hu : 0 ≤ U) (hf : U ≤ F) (hρ : ρ ≤ U*(1-m/2))
    (h₁ : moment B p.x ≤ m) (h₂ : moment B b ≤ m)
    (he : expense U F R ρ p.d p.z ≤ L) :
    cost p b U F + R*Mix.variance p.d p.z ≤
      U+L+ρ*(p.z-((1-p.d)*moment B p.x+p.d*moment B b)) := by
  have h₃ := hρ.trans (mul_le_mul_of_nonneg_right hf (by linarith : 0 ≤ 1-m/2))
  unfold cost
  unfold expense at he
  linarith only [he,mul_le_mul_of_nonneg_left (saving (moment_nn ..) h₁ hu hρ)
    (sub_nonneg.mpr p.top),mul_le_mul_of_nonneg_left
      (saving (moment_nn ..) h₂ (hu.trans hf) h₃) p.hd.le]

variable [IsFiniteMeasure B.intensity]

lemma Segment.moment (h : Segment B x b) : Subthree.Poisson.moment B x ≤ Subthree.Poisson.moment B b :=
  integral_mono h.bx.weight.int h.bb.weight.int (fun i => φ_inc (h.pos i) (h.le i))

lemma Frame.choose (h : Frame B x b y c) (f : Arm U F R ρ m L) (g : Arm V H R ρ m K) :
    ∃ d : Weights, d.1 = f.pick (volumeCost B x (Frame.ref x b y c d)) ∧
      d.2 = g.pick (volumeCost B y (Frame.ref x b y c d)) := by
  let op : Weights →o Weights := ⟨fun d =>
    (f.pick (volumeCost B x (Frame.ref x b y c d)),
     g.pick (volumeCost B y (Frame.ref x b y c d))), by
      intro d e hd
      exact ⟨f.pick.monotone (volume_mono h.left.bx (h.bounded d) (h.bounded e)
        (h.first d) (h.mono hd)),g.pick.monotone (volume_mono h.right.bx (h.bounded d)
          (h.bounded e) (h.second d) (h.mono hd))⟩⟩
  exact ⟨OrderHom.lfp op,congrArg Prod.fst op.map_lfp.symm,congrArg Prod.snd op.map_lfp.symm⟩

theorem Frame.afford (h : Frame B x b y c) (p : Bank U F V H R P) :
    ∃ (G : M → ℝ) (r s : Mix B G), Bdd B G ∧ r.x = x ∧ s.x = y ∧
      (∀ i, b i ≤ r.y i) ∧ (∀ i, c i ≤ s.y i) ∧
      cost r b U F + cost s c V H + R*(Mix.variance r.d r.z+Mix.variance s.d s.z) ≤ P := by
  by_cases hl : p.m ≤ moment B b + moment B c
  · let g := Frame.top b c
    have bg : Bdd B g := h.left.bb.high h.right.bb
    let r : Mix B g := ⟨x,g,1,h.left.bx,bg,one_pos,le_rfl,fun _ => by ring⟩
    let s : Mix B g := ⟨y,g,1,h.right.bx,bg,one_pos,le_rfl,fun _ => by ring⟩
    refine ⟨g,r,s,bg,rfl,rfl,fun _ => le_max_left _ _,fun _ => le_max_right _ _,?_⟩
    simpa [cost,r,s,Mix.variance] using big p (moment_nn ..) (moment_nn ..) hl
  obtain ⟨d,h1,h2⟩ := h.choose p.first p.second
  have bg := h.bounded d
  obtain ⟨r,rx,rd,ry⟩ := h.left.compensate bg d.1 (by rw [h1]; exact p.first.pos _)
    (fun i => (le_max_left _ _).trans_eq (h.ex d i).symm)
  obtain ⟨s,sx,sd,sy⟩ := h.right.compensate bg d.2 (by rw [h2]; exact p.second.pos _)
    (fun i => (le_max_right _ _).trans_eq (h.ex d i).symm)
  refine ⟨_,r,s,bg,rx,sx,ry,sy,?_⟩
  have hm : r.z+s.z ≤ ((1-r.d)*moment B r.x+r.d*moment B b)+
      ((1-s.d)*moment B s.x+s.d*moment B c) := by
    rw [volume_eq,volume_eq,rd,sd,rx,sx]
    exact (h.volumes d).trans (h.saving d)
  have hr : moment B r.x ≤ moment B b := by rw [rx]; exact h.left.moment
  have hs : moment B s.x ≤ moment B c := by rw [sx]; exact h.right.moment
  have hb : moment B b ≤ p.m := by linarith [moment_nn B c]
  have hc : moment B c ≤ p.m := by linarith [moment_nn B b]
  have hz : r.z+s.z ≤ p.m := by
    linarith only [hm,hl,mul_le_mul_of_nonneg_left hr (sub_nonneg.mpr r.top),
      mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr s.top)]
  have rpick : r.d = (p.first.pick r.z).val := by rw [rd,volume_eq,rx,h1]
  have spick : s.d = (p.second.pick s.z).val := by rw [sd,volume_eq,sx,h2]
  have ar := arm_charge (b := b) (L := p.L) (R := R) r p.top p.hu p.hf p.red
    (hr.trans hb) hb (by rw [rpick]; exact p.first.charge _ r.z_nn (by linarith [s.z_nn]))
  have az := arm_charge (b := c) (L := p.K) (R := R) s p.top p.hv p.hh p.blue
    (hs.trans hc) hc (by rw [spick]; exact p.second.charge _ s.z_nn (by linarith [r.z_nn]))
  linarith only [ar,az,p.small,mul_le_mul_of_nonneg_left hm p.dep]

omit [IsFiniteMeasure B.intensity] in
lemma frame (h : Local B a) (T : Test) :
    Frame B (a.jump true) (a.B true T.t) (a.jump false) (a.B false T.s) := by
  refine ⟨⟨h.bdd _,h.linear _ _,h.pos _,fun i => le_add_of_nonneg_right
    (mul_nonneg T.ht.1 (h.pos _ i))⟩,⟨h.bdd _,h.linear _ _,h.pos _,fun i =>
      le_add_of_nonneg_right (mul_nonneg T.hs.1 (h.pos _ i))⟩,?_,?_⟩
  · exact fun i => add_le_add le_rfl (mul_le_of_le_one_left (h.pos _ _) T.ht.2)
  · intro i
    rw [add_comm]
    exact add_le_add le_rfl (mul_le_of_le_one_left (h.pos _ _) T.hs.2)

omit [IsFiniteMeasure B.intensity] in
theorem small {T : Test} (h : Local B a) (ha : ∀ j, Available μ B a j)
    (ht : RationalTest T.t) (hs : RationalTest T.s)
    (hu : T.u*a.cost (.mixed true T.t) ≤ U) (hf : T.u*a.cost (.deleted true T.t) ≤ F)
    (hv : T.v*a.cost (.mixed false T.s) ≤ V) (hh : T.v*a.cost (.deleted false T.s) ≤ H)
    (p : Bank U F V H R P) : Small B a μ T R P := by
  have := h.finite
  obtain ⟨g,r,s,bg,rx,sx,ry,sy,hp⟩ := (frame h T).afford p
  exact ⟨g,r,s,U,F,V,H,bg,⟨rx,ry,ht,T.hu.le,hu,hf,ha true⟩,
    ⟨sx,sy,hs,T.hv.le,hv,hh,ha false⟩,hp⟩

#print axioms Heat.Window.small
end Heat.Window
