import Fine.Initial

/-! The price criterion and the compactness step. The hypotheses refer
only to the fixed profile, local budgets, and forbidden score states.
Adapted from Overlaps.Patches. -/
noncomputable section
namespace Fine
open Subthree (Setting)
open Overlaps Overlaps.Bounds Real Set Filter

def Ready (i : ℕ) (d : ℝ) : Prop :=
  ∃ (s : Setting) (P : Plan s), P.fits d ∧ P.ends i ∧ P.toPlan.Admissible

/-- A slope segment may use the original or reversed colour order. -/
def Criterion : Prop :=
  ∀ i : ℕ, 32 ≤ i → i < 1600 → ∀ d : ℝ, 1-exp (-slope i) ≤ d → d ≤ 1 →
    Ready i d ∨ Ready (3199-i) (1-d)

structure Patch (i : ℕ) where
  s : Setting
  P : Plan s
  adm : P.toPlan.Admissible
  flip : Bool
  ends : P.ends (if flip then 3199-i else i)
  t : ℝ
  ht : 0 < t
  ht' : t ≤ 1
  hz : P.z+2*t ≤ 1

def patchDegree (b : Bool) (d : ℝ) := if b then 1-d else d

namespace Patch
variable {i : ℕ} (a : Patch i)

def region : Set ℝ := {d | a.P.p+3*a.t < patchDegree a.flip d ∧
    (0 < a.s.u → a.P.z+3*a.t < 1-patchDegree a.flip d)}

lemma region_open : IsOpen a.region := by
  have hc : Continuous (patchDegree a.flip) := by
    unfold patchDegree
    split <;> fun_prop
  by_cases hu : 0 < a.s.u
  · simp only [region,hu,forall_true_left,Set.ofPred_and]
    exact (isOpen_lt continuous_const hc).inter
      (isOpen_lt continuous_const (continuous_const.sub hc))
  · simp only [region,hu,false_implies,and_true]
    exact isOpen_lt continuous_const hc

def bill (k l : ℕ) := if a.flip then a.P.rate l k else a.P.rate k l

lemma positive {i : ℕ} (a : Patch i) (hi : i < 1600)
    {v : ℝ} (hv : 0 ≤ v) (hv' : v ≤ 1) :
    0 < a.P.slack (patchDegree a.flip (mix (x i) (x (i+1)) v))
      (mix (F i) (F (i+1)) v) := by
  have h := a.ends
  unfold patchDegree
  split <;> rename_i e <;> simp only [e,↓reduceIte] at h
  · exact reflected_inside hi h hv hv'
  · exact a.P.inside h hv hv'

lemma uniform_gap (hi : i < 1600) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ k l, 0 < k+l → core k l i →
      ((k:ℝ)+l)*δ ≤ (1+a.s.w+a.s.u)*line i k l - a.bill k l := by
  let f := fun v => a.P.slack (patchDegree a.flip (mix (x i) (x (i+1)) v))
    (mix (F i) (F (i+1)) v)
  have hf : Continuous f := by
    unfold f Plan.slack margin patchDegree mix
    split <;> fun_prop
  obtain ⟨v,hv,hm⟩ := (isCompact_Icc (a := (0:ℝ)) (b := 1)).exists_isMinOn
    ⟨0,le_rfl,zero_le_one⟩ hf.continuousOn
  refine ⟨f v, a.positive hi hv.1 hv.2, ?_⟩
  intro k l hn hkl
  have hn' : 0 < (k:ℝ)+l := by exact_mod_cast hn
  obtain ⟨t,ht,ht',hx,hg⟩ := hkl.coords hn'
  have he : ((k:ℝ)+l) * f t = (1+a.s.w+a.s.u)*line i k l - a.bill k l := by
    have h1 := congrArg (fun z => z*(a.P.a+a.P.eNew)) hx
    have h2 := congrArg (fun z => z*(a.P.bNew+a.P.c)) hx
    rw [← hg]
    unfold f Plan.slack margin patchDegree bill Plan.rate
    split <;> linarith only [h1,h2]
  rw [← he]
  exact mul_le_mul_of_nonneg_left (hm (show t ∈ Icc (0:ℝ) 1 from ⟨ht,ht'⟩)) hn'.le

lemma large_gap (hi : i < 1600) : ∃ η : ℝ, 0 < η ∧ ∀ L : ℝ,
    ∀ᶠ n : ℕ in atTop, ∀ k l : ℕ, k+l = n → ∀ g, Anchor k l i g →
      a.bill k l + η*((k:ℝ)+l) + L < (1+a.s.w+a.s.u)*g := by
  obtain ⟨δ,hd,hgap⟩ := a.uniform_gap hi
  refine ⟨δ/2,half_pos hd,?_⟩
  intro L
  let w := 1+a.s.w+a.s.u
  have hw : 0 < w := by unfold w; linarith [a.s.hw,a.s.hu]
  let b := a.P.a+a.P.eNew+a.P.bNew+a.P.c
  have hbig := (tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop ((L+δ+w*|slope i|+b)/(δ/2)))
  filter_upwards [hbig,eventually_ge_atTop 2] with n hhn hn
  intro k l he g ha
  obtain ⟨l',hl',hlo,hhi,hg⟩ := ha.atPoint
  have h1 := hgap k l' (by omega) hl'
  have h2 : 0 ≤ (l:ℝ)-l' := sub_nonneg.mpr (by exact_mod_cast hlo)
  have h3 : (l:ℝ)-l' ≤ 1 := by
    have h' : (l:ℝ) ≤ (l':ℝ)+1 := by exact_mod_cast hhi
    linarith
  have h4 : a.bill k l ≤ a.bill k l' + b := by
    have hred := mul_le_mul_of_nonneg_left h3 (add_nonneg a.P.ha a.P.heNew)
    have hblue := mul_le_mul_of_nonneg_left h3 (add_nonneg a.P.hbNew a.P.hc)
    unfold b bill Plan.rate
    split <;> linarith only [hred,hblue,a.P.ha,a.P.heNew,a.P.hbNew,a.P.hc]
  have h5 : line i k l' ≤ g + |slope i| := by
    have h6 := mul_le_mul (neg_le_abs (slope i)) h3 h2 (abs_nonneg _)
    linarith only [h6,hg]
  have h7 := (div_lt_iff₀ (half_pos hd)).mp hhn
  rw [← he,Nat.cast_add] at h7
  unfold w at h7 hw
  linarith only [h1,h4,h7,mul_le_mul_of_nonneg_left h5 hw.le,mul_le_mul_of_nonneg_right h3 hd.le]

end Patch

lemma patch_at {i : ℕ} {d : ℝ} (b : Bool)
    (h : Ready (if b then 3199-i else i) (patchDegree b d)) :
    ∃ a : Patch i, d ∈ a.region := by
  obtain ⟨s,P,⟨hp,hz⟩,he,had⟩ := h
  let v := if 0 < s.u then 1-patchDegree b d-P.z else 1
  have hv : 0 < v := by unfold v; split <;> [exact sub_pos.mpr (hz ‹_›);norm_num]
  have ht : 0 < min (min (patchDegree b d-P.p) v) (min (1-P.z) 1) :=
    lt_min (lt_min (sub_pos.mpr hp) hv) (lt_min (sub_pos.mpr P.hz') one_pos)
  obtain ⟨t,h0,ht'⟩ := exists_between (div_pos ht (by norm_num : (0:ℝ) < 3))
  rw [lt_div_iff₀ (by norm_num : (0:ℝ) < 3)] at ht'
  simp only [lt_min_iff] at ht'
  refine ⟨⟨s,P,had,b,he,t,h0,by linarith,by linarith⟩,?_⟩
  change P.p+3*t < patchDegree b d ∧ (0 < s.u → P.z+3*t < 1-patchDegree b d)
  constructor
  · linarith
  · intro h
    have hv' := ht'.1.2
    simp only [v,h,↓reduceIte] at hv'
    linarith

theorem menu (coverage : Criterion) {i : ℕ} (hi : 32 ≤ i) (hi' : i < 1600) :
    ∃ S : Finset (Patch i), ∀ d : ℝ, 1-exp (-slope i) ≤ d → d ≤ 1 → ∃ a ∈ S, d ∈ a.region := by
  have hc : Icc (1-exp (-slope i)) 1 ⊆ ⋃ a : Patch i, a.region := by
    intro d hd
    apply Set.mem_iUnion.mpr
    rcases coverage i hi hi' d hd.1 hd.2 with h|h
    · exact patch_at false h
    · exact patch_at true h
  obtain ⟨S,hS⟩ := isCompact_Icc.elim_finite_subcover _ Patch.region_open hc
  refine ⟨S,?_⟩
  intro d hd hu
  simpa only [Set.mem_iUnion,exists_prop] using hS (show d ∈ Icc (1-exp (-slope i)) 1 from ⟨hd,hu⟩)

end Fine
