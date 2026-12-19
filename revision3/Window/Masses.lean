import Window.Combine
import Window.Marks

/-! The reference intensity and the two compensating tilts on one
window. The weights are selected only after the two mark masses are known. -/
noncomputable section
namespace Heat.Window
open Subthree.Poisson Subthree.Compare Ramsey Real MeasureTheory Filter
variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} {B : Subthree.Poisson.Window Ω M} {a : Model Ω M}
  {x b G H : M → ℝ}

abbrev UnitI := Set.Icc (0:ℝ) 1
abbrev Weights := UnitI × UnitI

lemma log_bdd (h : Bdd B H) (hn : ∀ i, 1 ≤ H i) : Bdd B (fun i => log (H i)) := by
  obtain ⟨c,hc⟩ := h.bound
  refine ⟨h.meas.log, c, ?_⟩
  filter_upwards [hc] with i hi
  rw [abs_of_nonneg (log_nonneg (hn i))]
  exact ((log_le_sub_one_of_pos (zero_lt_one.trans_le (hn i))).trans
    (sub_le_self _ zero_le_one)).trans ((le_abs_self _).trans hi)

structure Segment (B : Subthree.Poisson.Window Ω M) (x b : M → ℝ) : Prop where
  bx : Bdd B x
  bb : Bdd B b
  pos : ∀ i, 0 ≤ x i
  le : ∀ i, x i ≤ b i

def interp (x b : M → ℝ) (d : UnitI) (i : M) :=
  (1-d.val)*exp (x i)+d.val*exp (b i)

namespace Segment
variable (h : Segment B x b)
include h
lemma lower (d : UnitI) (i : M) : exp (x i) ≤ interp x b d i := by
  unfold interp
  linarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.le i)) d.property.1]

lemma upper (d : UnitI) (i : M) : interp x b d i ≤ exp (b i) := by
  unfold interp
  linarith only [mul_le_mul_of_nonneg_left (exp_le_exp.mpr (h.le i))
    (sub_nonneg.mpr d.property.2)]

lemma mono {d e : UnitI} (hd : d ≤ e) (i : M) : interp x b d i ≤ interp x b e i := by
  unfold interp
  linarith only [mul_nonneg (sub_nonneg.mpr (show d.val ≤ e.val from hd))
    (sub_nonneg.mpr (exp_le_exp.mpr (h.le i)))]

lemma bdd (d : UnitI) : Bdd B (interp x b d) :=
  (h.bx.ex.scale (1-d.val)).add (h.bb.ex.scale d.val)

lemma compensate (bg : Bdd B G) (d : UnitI) (hd : 0 < d.val)
    (hc : ∀ i, interp x b d i ≤ exp (G i)) :
    ∃ p : Mix B G, p.x = x ∧ p.d = d.val ∧ ∀ i, b i ≤ p.y i := by
  let f (i : M) := (exp (G i)-(1-d.val)*exp (x i))/d.val
  have hf : Bdd B f := (bg.ex.sub (h.bx.ex.scale (1-d.val))).div d.val
  have hb (i : M) : exp (b i) ≤ f i := by
    apply (le_div_iff₀ hd).mpr
    have he := hc i
    unfold interp at he
    linarith only [he]
  have hn (i : M) : 1 ≤ f i := (one_le_exp_iff.mpr ((h.pos i).trans (h.le i))).trans (hb i)
  have he (i : M) : exp (log (f i)) = f i := exp_log (zero_lt_one.trans_le (hn i))
  refine ⟨⟨x,fun i => log (f i),d.val,h.bx,log_bdd hf hn,hd,d.property.2,?_⟩,
    rfl,rfl,fun i => exp_le_exp.mp ((hb i).trans_eq (he i).symm)⟩
  intro i
  rw [he]
  unfold f
  rw [mul_div_cancel₀ _ hd.ne',add_sub_cancel]

end Segment

def volumeCost (B : Subthree.Poisson.Window Ω M) (x G : M → ℝ) :=
  ∫ i, Marks.loss (x i) (G i) ∂B.intensity

lemma volume_eq (p : Mix B G) : p.z = volumeCost B p.x G := by
  unfold Mix.z cov volumeCost Marks.loss
  rw [← integral_div]
  simp only [mul_assoc,← sq,sub_sq_comm (1:ℝ)]

lemma loss_int [IsFiniteMeasure B.intensity] (hx : Bdd B x) (hg : Bdd B G) :
    Integrable (fun i => Marks.loss (x i) (G i)) B.intensity := by
  have h := (Bdd.const B 1).sub (hx.sub hg).ex
  simp only [Marks.loss,sq]
  exact (hg.ex.mul (h.mul h) |>.div 2).int

lemma volume_mono [IsFiniteMeasure B.intensity] (hx : Bdd B x) (hg : Bdd B G)
    (hh : Bdd B H) (hl : ∀ i, x i ≤ G i) (he : ∀ i, G i ≤ H i) :
    volumeCost B x G ≤ volumeCost B x H := by
  apply integral_mono (loss_int hx hg) (loss_int hx hh)
  intro i
  have hn : 0 ≤ 1-exp (x i-G i) := sub_nonneg.mpr (exp_le_one_iff.mpr (by linarith [hl i]))
  have hu : 1-exp (x i-G i) ≤ 1-exp (x i-H i) :=
    sub_le_sub_left (exp_le_exp.mpr (sub_le_sub_left (he i) _)) _
  simp only [Marks.loss]
  gcongr
  exact he i

structure Frame (B : Subthree.Poisson.Window Ω M) (x b y c : M → ℝ) : Prop where
  left : Segment B x b
  right : Segment B y c
  bl : ∀ i, b i ≤ x i+y i
  cl : ∀ i, c i ≤ x i+y i

namespace Frame
variable {y c : M → ℝ} (h : Frame B x b y c)
def top (b c : M → ℝ) (i : M) := max (b i) (c i)
def ref (x b y c : M → ℝ) (d : Weights) (i : M) :=
  log (max (interp x b d.1 i) (interp y c d.2 i))

include h
lemma ex (d : Weights) (i : M) :
    exp (ref x b y c d i) = max (interp x b d.1 i) (interp y c d.2 i) :=
  exp_log ((exp_pos _).trans_le ((h.left.lower d.1 i).trans (le_max_left _ _)))

lemma bounded (d : Weights) : Bdd B (ref x b y c d) :=
  log_bdd ((h.left.bdd d.1).high (h.right.bdd d.2)) fun i =>
    (one_le_exp_iff.mpr (h.left.pos i)).trans ((h.left.lower d.1 i).trans (le_max_left _ _))

lemma first (d : Weights) (i : M) : x i ≤ ref x b y c d i :=
  exp_le_exp.mp ((h.left.lower _ i).trans ((le_max_left _ _).trans_eq (h.ex d i).symm))

lemma second (d : Weights) (i : M) : y i ≤ ref x b y c d i :=
  exp_le_exp.mp ((h.right.lower _ i).trans ((le_max_right _ _).trans_eq (h.ex d i).symm))

lemma last (d : Weights) (i : M) : ref x b y c d i ≤ top b c i := by
  rw [← exp_le_exp,h.ex]
  exact max_le ((h.left.upper _ i).trans (exp_le_exp.mpr (le_max_left _ _)))
    ((h.right.upper _ i).trans (exp_le_exp.mpr (le_max_right _ _)))

lemma mono {d e : Weights} (hd : d ≤ e) (i : M) : ref x b y c d i ≤ ref x b y c e i := by
  rw [← exp_le_exp,h.ex,h.ex]
  exact max_le_max (h.left.mono hd.1 i) (h.right.mono hd.2 i)

variable [IsFiniteMeasure B.intensity]

lemma volumes (d : Weights) :
    volumeCost B x (ref x b y c d) + volumeCost B y (ref x b y c d) ≤
    moment B (ref x b y c d) := by
  have bg := h.bounded d
  unfold volumeCost
  rw [← integral_add (loss_int h.left.bx bg) (loss_int h.right.bx bg)]
  apply integral_mono ((loss_int h.left.bx bg).add (loss_int h.right.bx bg)) bg.weight.int
  intro i
  exact Marks.common (h.left.pos i) (h.first d i) (h.second d i)
    ((h.last d i).trans (max_le (h.bl i) (h.cl i)))

lemma saving (d : Weights) :
    moment B (ref x b y c d) ≤
      ((1-d.1.val)*moment B x+d.1.val*moment B b) +
      ((1-d.2.val)*moment B y+d.2.val*moment B c) := by
  have i1 := (h.left.bx.weight.int.const_mul (1-d.1.val)).add
    (h.left.bb.weight.int.const_mul d.1.val)
  have i2 := (h.right.bx.weight.int.const_mul (1-d.2.val)).add
    (h.right.bb.weight.int.const_mul d.2.val)
  apply (integral_mono (h.bounded d).weight.int (i1.add i2) ?_).trans_eq
  · rw [integral_add' i1 i2]
    unfold moment
    simp only [Pi.add_apply,integral_add (h.left.bx.weight.int.const_mul _)
      (h.left.bb.weight.int.const_mul _),integral_add (h.right.bx.weight.int.const_mul _)
      (h.right.bb.weight.int.const_mul _),integral_const_mul]
  intro i
  have hn (z w : ℝ) (t : UnitI) : 0 ≤ (1-t.val)*φ z+t.val*φ w :=
    add_nonneg (mul_nonneg (sub_nonneg.mpr t.property.2) (φ_nn _))
      (mul_nonneg t.property.1 (φ_nn _))
  rcases max_choice (interp x b d.1 i) (interp y c d.2 i) with e|e
  · exact (Marks.mixture_phi d.1.property.1 d.1.property.2
      (show exp (ref x b y c d i) = (1-d.1.val)*exp (x i)+d.1.val*exp (b i)
        from (h.ex d i).trans e)).trans (le_add_of_nonneg_right (hn (y i) (c i) d.2))
  · exact (Marks.mixture_phi d.2.property.1 d.2.property.2
      (show exp (ref x b y c d i) = (1-d.2.val)*exp (y i)+d.2.val*exp (c i)
        from (h.ex d i).trans e)).trans (le_add_of_nonneg_left (hn (x i) (b i) d.1))

end Frame
end Heat.Window
