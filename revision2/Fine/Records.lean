import Fine.Cover

/-! Inductive records for the new price criterion, including the finite
correction to the degree when the diagonal is removed. -/
noncomputable section
namespace Fine
open Subthree (Setting)
open Overlaps Real Filter Finset
open Overlaps.Cert (density)
variable {V : Type} [Fintype V] [DecidableEq V] {C : Colour V} {W : Finset V}
  {k l i : ℕ} {g : ℝ}

/-- Uniform induction data on all smaller pairs of clique sizes. -/
structure Record (C : Colour V) (W : Finset V) (k l : ℕ) (g : ℝ) : Prop where
  nonempty : W.Nonempty
  large : g ≤ log W.card
  bad : C.Bad W k l
  bound : ∀ j ≤ k, ∀ m ≤ l, ∀ Y ⊆ W, C.Bad Y j m → Y.Nonempty →
    ∀ u a b : ℝ, 0 ≤ u → supports u a b →
      u*log Y.card ≤ u*(log W.card - g) + a*j + b*m

namespace Record
omit [Fintype V] [DecidableEq V]
variable (h : Record C W k l g)

include h in
lemma swap : Record C.swap W l k g := by
  refine ⟨h.nonempty,h.large,h.bad.swap,?_⟩
  intro j hj m hm Y hy hb hn u a b hu hd
  have he : C.swap.swap = C := by cases C; simp [Colour.swap]
  have hb' := hb.swap
  rw [he] at hb'
  have hx := h.bound m hm j hj Y hy hb' hn u b a hu hd.swap
  linarith only [hx]

include h in
lemma control {s : Setting} (P : Plan s) : Control P C W k l (log W.card-g) := by
  constructor
  · intro j hj Y hy hb hn
    simpa using h.bound j hj l le_rfl Y hy hb hn 1 P.a P.bNew zero_le_one P.sup1New
  · intro m hm Z hz hb hn
    exact h.bound k le_rfl m hm Z hz hb hn s.u P.eNew P.c s.hu P.sup2New.swap

include h in
lemma card_pos : 0 < (W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr h.nonempty

end Record

def proxy (i : ℕ) (C : Colour V) (W : Finset V) (v : V) :=
  max (1-exp (-slope i)) (density C W true v)

structure RangeOK (C : Colour V) (W : Finset V) (i : ℕ) : Prop where
  low : ∀ v ∈ W, density C W false v ≤ exp (-slope i)

omit [Fintype V] in
lemma density_sum {v : V} (hw : W.Nonempty) (hv : v ∈ W) (C : Colour V) :
    density C W true v + density C W false v + 1/W.card = 1 := by
  have h : 0 < (W.card:ℝ) := by exact_mod_cast Finset.card_pos.mpr hw
  rw [density,density,← add_div,← add_div,div_eq_iff h.ne',one_mul]
  exact_mod_cast C.partition hv

omit [Fintype V] in
lemma proxy_le (i : ℕ) {v : V} (hw : W.Nonempty) (hv : v ∈ W) (C : Colour V) :
    proxy i C W v ≤ 1 := by
  apply max_le (sub_le_self _ (exp_pos _).le)
  have hd : 0 ≤ density C W false v := by unfold density; positivity
  linarith only [density_sum hw hv C,hd, show 0 ≤ (1:ℝ)/W.card by positivity]

namespace Patch
variable (a : Patch i)

def oriented (C : Colour V) := if a.flip then C.swap else C

omit [Fintype V] in
lemma enable (h : RangeOK C W i) (hw : W.Nonempty) {v : V} (hv : v ∈ W)
    (ht : 1/(W.card:ℝ) ≤ a.t) (hr : proxy i C W v ∈ a.region) :
    a.P.eligible (a.oriented C) W a.t v := by
  have he := density_sum hw hv C
  have hl : proxy i C W v ≤ density C W true v + a.t := by
    apply max_le
    · linarith only [he,h.low v hv,ht]
    · linarith only [a.ht]
  have hb : 1 - proxy i C W v ≤ density C W false v + a.t := by
    have hu : density C W true v ≤ proxy i C W v := le_max_right _ _
    linarith only [he,hu,ht]
  have h1 : density C.swap W true v = density C W false v := by rw [density,density,C.swap_cut]
  have h2 : density C.swap W false v = density C W true v := by rw [density,density,C.swap_cut']
  rcases hr with ⟨ha,hz⟩
  unfold Plan.eligible oriented
  unfold patchDegree at ha hz
  split <;> rename_i e <;> simp [e] at ha hz
  · rw [h1,h2]
    exact ⟨by linarith only [hb,ha],fun hu => by linarith only [hl,hz hu]⟩
  · exact ⟨by linarith only [hl,ha],fun hu => by linarith only [hb,hz hu]⟩

lemma scarce (hi : i < 1600) {f : ℝ} (hf : 0 < f) :
    ∀ᶠ T : ℝ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V)
      (W J : Finset V) (k l : ℕ) (g : ℝ), Record C W k l g → Anchor k l i g →
      RangeOK C W i → T < (k:ℝ)+l → T < W.card → J ⊆ W →
      (∀ v ∈ J, proxy i C W v ∈ a.region) → (J.card:ℝ) < f*W.card := by
  obtain ⟨η,hη,hgap⟩ := a.large_gap hi
  obtain ⟨N₀,H⟩ := a.P.abundance a.adm a.ht a.ht' a.hz hf hη
  obtain ⟨N,hN⟩ := eventually_atTop.1 (hgap (-(a.s.w*log f)))
  filter_upwards [eventually_ge_atTop (N₀:ℝ),eventually_ge_atTop (N:ℝ),eventually_ge_atTop (1/a.t)] with T hT₀ hT hT'
  intro V inst de C W J k l g h ha hr hk hw hj hm
  have hn₀ : N₀ ≤ k+l := by exact_mod_cast (hT₀.trans hk.le)
  have hn : N ≤ k+l := by exact_mod_cast (hT.trans hk.le)
  have ht : 1/(W.card:ℝ) ≤ a.t := by
    rw [div_le_iff₀ h.card_pos,mul_comm]
    exact (div_le_iff₀ a.ht).mp (hT'.trans hw.le)
  have he := fun v hv => a.enable hr h.nonempty (hj hv) ht (hm v hv)
  have hg := hN (k+l) hn k l rfl g ha
  by_contra! hmany
  unfold oriented at he
  unfold bill at hg
  split at hg <;> rename_i e <;> simp [e] at he
  · have hu := H C.swap W J l k _ (by omega) h.nonempty h.bad.swap (h.swap.control a.P) hj he hmany
    linarith only [hg, hu,mul_le_mul_of_nonneg_left h.large a.s.hw.le]
  · have hu := H C W J k l _ hn₀ h.nonempty h.bad (h.control a.P) hj he hmany
    linarith only [hg, hu,mul_le_mul_of_nonneg_left h.large a.s.hw.le]

end Patch

theorem no_record_at (cover : Criterion) {i : ℕ} (hi : 32 ≤ i) (hi' : i < 1600) :
    ∀ᶠ T : ℝ in atTop, ∀ {V : Type} [Fintype V] [DecidableEq V] (C : Colour V)
      (W : Finset V) (k l : ℕ) (g : ℝ), Record C W k l g → Anchor k l i g →
      RangeOK C W i → T < (k:ℝ)+l → T < W.card → False := by
  classical
  obtain ⟨S,hS⟩ := menu cover hi hi'
  let f := 1/((S.card:ℝ)+1)
  have hf : 0 < f := by unfold f; positivity
  have hAll := (eventually_all_finite S.finite_toSet).mpr
    (fun a _ => Patch.scarce (i := i) a hi' hf)
  filter_upwards [hAll] with T hT
  intro V inst de C W k l g h ha hr hk hw
  let J := fun a : Patch i => W.filter fun v => proxy i C W v ∈ a.region
  have hc : W ⊆ S.biUnion J := by
    intro v hv
    obtain ⟨a,hmem,hv'⟩ := hS (proxy i C W v) (le_max_left _ _) (proxy_le i h.nonempty hv C)
    exact mem_biUnion.mpr ⟨a,hmem,mem_filter.mpr ⟨hv,hv'⟩⟩
  have hbound : ∀ a ∈ S, ((J a).card:ℝ) ≤ f*W.card := fun a ha' =>
    (hT a ha' C W (J a) k l g h ha hr hk hw (filter_subset _ _)
      (fun v hv => (mem_filter.mp hv).2)).le
  have hu : (W.card:ℝ) ≤ ∑ a ∈ S, ((J a).card:ℝ) := by
    exact_mod_cast (card_le_card hc).trans card_biUnion_le
  replace hu := hu.trans (sum_le_sum hbound)
  rw [sum_const,nsmul_eq_mul,← mul_assoc] at hu
  have hlt : (S.card:ℝ)*f < 1 := by
    unfold f
    rw [← mul_div_assoc,mul_one,div_lt_one (by positivity)]
    linarith
  exact (not_lt_of_ge hu) (mul_lt_of_lt_one_left h.card_pos hlt)

end Fine
