import Heat.Sound

noncomputable section
namespace Heat.Proof
open Subthree.Grid
open Subthree (Setting Listed)
open Overlaps.Bounds Real
open Overlaps.Cert (S val val_S val_sub val_lt val_lt_one sPos upper_ok
  weak_mix mix_const mix_nn mix_pos)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

variable {a : Offer} {s : Setting} {i : ℕ} {d e t : ℝ}

def join (P Q : Plan s) (ht : 0 ≤ t) (ht' : t ≤ 1) : Plan s :=
  ⟨P.toPlan.blend Q.toPlan ht ht',mix P.bNew Q.bNew t,mix P.eNew Q.eNew t,
   mix_nn ht ht' P.hbNew Q.hbNew, mix_nn ht ht' P.heNew Q.heNew, by
     intro j hj
     have h := weak_mix ht ht' (P.sup1New j hj) (Q.sup1New j hj)
     simp only [Subthree.Plan.blend, mix] at h ⊢
     linarith only [h], by
     intro j hj
     have h := weak_mix ht ht' (P.sup2New j hj) (Q.sup2New j hj)
     simp only [Subthree.Plan.blend, mix] at h ⊢
     linarith only [h]⟩

lemma between (hd : Local a s i d) (he : Local a s i e) (ht : 0 ≤ t) (ht' : t ≤ 1) :
    Local a s i (mix d e t) := by
  obtain ⟨P,hP,hp,u,hu,hu',hU⟩ := hd
  obtain ⟨Q,hQ,hq,v,hv,hv',hV⟩ := he
  refine ⟨join P Q ht ht',P.toPlan.blend_fits Q.toPlan ht ht' hP hQ,?_,
    mix u v t,mix_nn ht ht' hu hv,?_,?_⟩
  · have h (l f : ℝ) : (join P Q ht ht').slack l f = mix (P.slack l f) (Q.slack l f) t := by
      simp only [join,Plan.slack,margin,Subthree.Plan.blend,mix]
      ring
    simp only [Plan.ends,h]
    exact ⟨mix_pos ht ht' hp.1 hq.1,mix_pos ht ht' hp.2 hq.2⟩
  · exact (weak_mix ht ht' hu' hv').trans_eq (by rw [mix_const])
  · constructor <;>
      simp only [join,Subthree.Plan.blend,hU.p,hU.q,hU.a,hU.c,hV.p,hV.q,hV.a,hV.c,mix] <;>
      ring

def Pay := ∀ {s : Setting} (Q : Subthree.Plan s) (a : Offer), Provenance a →
    Linked a.o s → ∀ v : ℝ, 0 ≤ v → v ≤ 1 → Interpolates Q a.l a.r v → Q.Admissible

lemma piece_sound (pay : Pay) (all : offers.all valid = true)
    {z : Piece} {l : ℕ} (h : z.ok l i = true) (hl : val l ≤ d) (hr : d ≤ val z.stop) :
    Ready i d ∨ Ready (3199-i) (1-d) := by
  simp only [Piece.ok,Bool.and_eq_true] at h
  obtain ⟨⟨h₀,h₁⟩,h₂⟩ := h
  obtain ⟨hs,he,hj⟩ := of_decide_eq_true h₀
  obtain ⟨prov,hm⟩ := fromList hj
  have hok := List.all_eq_true.mp all _ hm
  simp only [valid,Bool.and_eq_true] at hok
  obtain ⟨⟨ho,hL⟩,hR⟩ := hok
  obtain ⟨s,hs'⟩ := Design.sound ho
  have hp := sub_pos.mpr (val_lt hs)
  let u := (d-val l)/(val z.stop-val l)
  have hu : 0 ≤ u := div_nonneg (sub_nonneg.mpr hl) hp.le
  have hu' : u ≤ 1 := (div_le_one hp).mpr (by linarith only [hr])
  have hu₀ : mix (val l) (val z.stop) u = d := by unfold mix u; field_simp; ring
  have huv : mix (val (orient z.flip l)) (val (orient z.flip z.stop)) u =
      patchDegree z.flip d := by
    cases z.flip
    · exact hu₀
    · simp only [orient,patchDegree,ite_true,val_sub (hs.le.trans he),val_sub he,val_S]
      unfold mix at hu₀ ⊢
      linarith only [hu₀]
  have h := between (point_sound hs' hL hR h₁) (point_sound hs' hL hR h₂) hu hu'
  rw [huv] at h
  obtain ⟨P,hf,hends,v,hv,hv',hint⟩ := h
  have hadm := pay P.toPlan _ prov hs' v hv hv' hint
  have r : Ready (axis z.flip i) (patchDegree z.flip d) := ⟨s,P,hf,hends,hadm⟩
  cases hflip : z.flip
  · rw [hflip] at r; exact .inl r
  · rw [hflip] at r; exact .inr r

lemma chain_sound (pay : Pay) (all : offers.all valid = true)
    {l : ℕ} {zs : List Piece} (h : chain i l zs = true) (hl : val l ≤ d) (hr : d ≤ 1)
    (hne : l < S) : Ready i d ∨ Ready (3199-i) (1-d) := by
  induction zs generalizing l with
  | nil =>
    simp only [chain,decide_eq_true_eq] at h
    omega
  | cons z zs ih =>
    simp only [chain,Bool.and_eq_true] at h
    rcases le_or_gt d (val z.stop) with h'|h'
    · exact piece_sound pay all h.1 hl h'
    have hstop : z.stop < S := by
      by_contra! hg
      exact (not_lt_of_ge hr) (lt_of_le_of_lt (val_S ▸ Overlaps.Cert.val_le hg) h')
    exact ih h.2 h'.le hstop
end Heat.Proof
