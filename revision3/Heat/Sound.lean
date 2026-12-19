import Heat.Cert

noncomputable section
namespace Heat.Proof
open Subthree.Grid
open Subthree (Setting Listed)
open Overlaps.Bounds Real
open Overlaps.Cert (S val val_nonneg val_lt val_pos val_lt_one val_zero val_S val_sub val_le sPos)
set_option maxRecDepth 16000
set_option maxHeartbeats 2500000

def Provenance (a : Offer) :=
  (∃ b ∈ Table.rows, b.uses a.o a.l a.r) ∨ (∃ t ∈ FineSolo.extendedOffers, outer t = a) ∨ ∃ t ∈ newSpans, ofSpan t = a

lemma fromList {j : ℕ} (hj : j < offers.length) : Provenance (get j) ∧ get j ∈ offers := by
  have hn : get j ∈ offers := by
    simp only [get,List.getD,List.getElem?_eq_getElem hj,Option.getD_some]
    exact List.getElem_mem _
  refine ⟨?_,hn⟩
  rcases List.mem_append.mp hn with hn|hn
  case inr =>
    right
    rcases List.mem_append.mp hn with hm|hm
    · exact Or.inl (List.mem_map.mp hm)
    · exact Or.inr (List.mem_map.mp hm)
  left
  obtain ⟨b,hb,hm⟩ := List.mem_flatMap.mp hn
  refine ⟨b,hb,?_⟩
  generalize get j = a at hm ⊢
  rcases List.mem_cons.mp hm with rfl|h
  · exact Or.inl ⟨rfl,rfl,rfl⟩
  right
  cases he : b.lane with
  | low _ => simp [he] at h
  | high z ss =>
    simp only [he,List.mem_cons,List.mem_map] at h
    rcases h with rfl|⟨sp,hsp,rfl⟩
    · exact Or.inl ⟨rfl,rfl,rfl⟩
    · exact Or.inr ⟨sp,hsp,rfl,rfl,rfl⟩

variable {a : Offer} {p : Point} {s : Setting}

lemma oldRow {o : Design} {z : Row} (hs : Linked o s) (h : validRow o z = true) :
    ∃ P : Subthree.Plan s, Terms P z := by
  simp only [validRow,Bool.and_eq_true] at h
  obtain ⟨hb,ht⟩ := h
  obtain ⟨hp,hp',hq,hq'⟩ := of_decide_eq_true hb
  obtain ⟨ha,hc⟩ := Rates.major ht
  rw [← hs.u] at hc
  exact ⟨⟨_,_,_,_,_,_,val_pos hp,val_lt_one hp',val_pos hq,val_lt_one hq',
    val_nonneg _,val_nonneg _,val_nonneg _,val_nonneg _,ha,hc⟩,rfl,rfl,rfl,rfl⟩

def v (p : Point) : ℝ := p.n / (p.t:ℝ)
def price (y t : ℕ) : ℝ := val y / t

lemma avg_price {x y : ℕ} (h : 0 < p.t) :
    mix (val x) (val y) (v p) = price (p.avg x y) p.t := by
  have ht : (0:ℝ) < p.t := by exact_mod_cast h
  have he : (p.t:ℝ) = p.m + (p.n:ℝ) := by simp [Point.t]
  unfold mix v price val Point.avg
  push_cast
  have hs := sPos
  field_simp
  rw [he]
  ring

lemma ordinate_eq (j : ℕ) : F j = (heightN j : ℝ)/(8*S) := by
  unfold F heightN
  split <;> norm_num [initial,height,S]

lemma support_ok {w y b t : ℕ} (ht : 0 < t)
    (h : knots.all (supportTest w y b t) = true) :
    supports (val w) (price y t) (val b) := by
  intro j hj
  have hh := List.all_eq_true.mp bracketed j hj
  simp only [brackets,decide_eq_true_eq] at hh
  obtain ⟨hl,hr,hlj,hjr,hlr,hr',h₀⟩ := hh
  have step (k : ℕ) (hk : k ∈ coarse) (hk' : k ≤ 3200) :
      3200*(ceiling k:ℝ)*w*t ≤ 8*(S:ℝ)*(k*(y:ℝ)+(3200-(k:ℝ))*b*t) := by
    have he := List.all_eq_true.mp h (k,ceiling k) (List.mem_map.mpr ⟨k,hk,rfl⟩)
    have e : 3200*(ceiling k:ℝ)*w*t ≤ 8*(S:ℝ)*(k*(y:ℝ)+((3200-k:ℕ):ℝ)*b*t) := by
      exact_mod_cast (of_decide_eq_true he)
    rw [Nat.cast_sub hk'] at e
    push_cast at e
    exact e
  have e : 3200*(heightN j:ℝ)*w*t ≤ 8*(S:ℝ)*(j*(y:ℝ)+(3200-(j:ℝ))*b*t) := by
    have hc : (((right j-left j:ℕ)):ℝ) * heightN j ≤
        ((right j-j:ℕ):ℝ) * ceiling (left j) + ((j-left j:ℕ):ℝ) * ceiling (right j) := by
      exact_mod_cast h₀
    rw [Nat.cast_sub hlr.le,Nat.cast_sub hjr,Nat.cast_sub hlj] at hc
    have hp : 0 < (right j:ℝ) - left j := sub_pos.mpr (by exact_mod_cast hlr)
    have ha : 0 ≤ (right j:ℝ) - j := sub_nonneg.mpr (by exact_mod_cast hjr)
    have hb : 0 ≤ (j:ℝ) - left j := sub_nonneg.mpr (by exact_mod_cast hlj)
    apply le_of_mul_le_mul_left _ hp
    linarith only [mul_le_mul_of_nonneg_left (step _ hl (hlr.le.trans hr')) ha,
      mul_le_mul_of_nonneg_left (step _ hr hr') hb,
      mul_le_mul_of_nonneg_right hc (show 0 ≤ 3200*(w:ℝ)*t by positivity)]
  have ht' : (0:ℝ) < t := by exact_mod_cast ht
  have hs := sPos
  rw [ordinate_eq]
  unfold x price val
  field_simp
  linarith only [e]

lemma budget_ok {i : ℕ} (hs : Linked a.o s) (ht : 0 < p.t)
    (h : budget p a i = true) :
    0 < margin s.w s.u (price (p.A a) p.t) (val p.b) (price (p.C a) p.t) (val p.e) (x i) (F i) := by
  obtain ⟨hi,hb⟩ := of_decide_eq_true h
  have e : 8*(S:ℝ)*(((3200-i:ℕ):ℝ)*(p.A a+(p.e:ℝ)*p.t)+i*((p.C a:ℝ)+p.b*p.t)) <
      3200*((S:ℝ)+a.o.w+a.o.u)*heightN i*p.t := by exact_mod_cast hb
  rw [Nat.cast_sub hi] at e
  push_cast at e
  have ht' : (0:ℝ) < p.t := by exact_mod_cast ht
  have hp := sPos
  rw [ordinate_eq,hs.w,hs.u]
  unfold margin x price val
  field_simp
  linarith only [e]

def Local (a : Offer) (s : Setting) (i : ℕ) (d : ℝ) : Prop :=
  ∃ P : Plan s, P.fits d ∧ P.ends i ∧ ∃ z : ℝ, 0 ≤ z ∧ z ≤ 1 ∧
    Interpolates P.toPlan a.l a.r z

lemma point_sound {d i : ℕ} (hs : Linked a.o s) (hl : validRow a.o a.l = true)
    (hr : validRow a.o a.r = true) (h : p.ok a d i = true) :
    Local a s i (val d) := by
  simp only [Point.ok,Bool.and_eq_true] at h
  obtain ⟨⟨⟨⟨ho,hA⟩,hC⟩,h0⟩,h1⟩ := h
  obtain ⟨ht,hp,hq⟩ := of_decide_eq_true ho
  obtain ⟨L,hL⟩ := oldRow hs hl
  obtain ⟨R,hR⟩ := oldRow hs hr
  have ht' : (0:ℝ) < p.t := by exact_mod_cast ht
  have hv : 0 ≤ v p := by unfold v; positivity
  have hv' : v p ≤ 1 := by
    apply (div_le_iff₀ ht').mpr
    rw [one_mul]; exact_mod_cast (Nat.le_add_left p.n p.m)
  let Q := L.blend R hv hv'
  have hi : Interpolates Q a.l a.r (v p) := by
    constructor <;> simp only [Q,Subthree.Plan.blend,hL.p,hL.q,hL.a,hL.c,hR.p,hR.q,hR.a,hR.c]
  have hqa : Q.a = price (p.A a) p.t := hi.a.trans (avg_price ht)
  have hqc : Q.c = price (p.C a) p.t := hi.c.trans (avg_price ht)
  have hsa := support_ok ht hA
  have hsc := support_ok ht hC
  rw [val_S,← hqa] at hsa
  rw [← hs.u,← hqc] at hsc
  let T : Plan s := ⟨Q,val p.b,val p.e,val_nonneg _,val_nonneg _,hsa,hsc⟩
  refine ⟨T,⟨?_,fun hu => ?_⟩,?_,v p,hv,hv',hi⟩
  · change Q.p < _
    rw [hi.p,avg_price ht]
    have e : (p.avg a.l.p a.r.p:ℝ) < d*(p.t:ℝ) := by exact_mod_cast hp
    have hsp := sPos
    unfold price val
    field_simp
    linarith only [e]
  · change Q.z < _
    rw [hi.q,avg_price ht]
    rcases hq with hq|hq
    · rw [hs.u,hq,val_zero] at hu
      exact False.elim ((lt_irrefl _) hu)
    have e : (p.avg a.l.q a.r.q:ℝ)+d*(p.t:ℝ) < S*(p.t:ℝ) := by exact_mod_cast hq
    have hsp := sPos
    unfold price val
    field_simp
    linarith only [e]
  · simp only [Plan.ends, Plan.slack,T,hqa,hqc]
    exact ⟨budget_ok hs ht h0,budget_ok hs ht h1⟩
end Heat.Proof
