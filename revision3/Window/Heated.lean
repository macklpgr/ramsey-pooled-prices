import Window.Scaled

/-! Two choices for the cost of the variance term. A boosted certificate
uses the wide column, which depends on the orientation of the test. -/
namespace Heat.Schedule
open Subthree Subthree.Numeric Subthree.Regular Subthree.Poisson Subthree.Marginal
open Subthree.Compare Ramsey Real MeasureTheory

variable {Ω M : Type} [MeasurableSpace Ω] [MeasurableSpace M]
  {μ : Measure Ω} [IsProbabilityMeasure μ] {a : Model Ω M}
  {D : ℕ → Subthree.Poisson.Window Ω M} {x y : Site} {k l : Q} {i : Band} {j : Bool}

def factor (u : Q) (j : Bool) : Q := if j then 1+u else 1

lemma positive (u : Q) (j : Bool) : 0 < (factor u j).v := by
  have := u.nn
  cases j <;> simp [factor] ; linarith

def heated (x y : Site) (t : Trial) (j : Bool) (R u L : Q) (b : Budget) :=
  let r := t.row
  price x y (t.duo j).x.u.atT (firstT r j) (factor u j) b.U b.F (light r j) &&
  price y x (t.duo j).y.u.atT (firstT r (!j)) (factor u (!j)) b.V b.H (light r (!j)) &&
  (b.P+R*u*u).lt (value r+u*L) &&
  b.ok (R*(1+u)*(1+u))

omit [IsProbabilityMeasure μ] in
lemma heated_ok {t : Trial} {R u L : Q} {b : Budget} (c : Case D a μ x y k l i j)
    (h : heated x y t j R u L b = true) :
    Normal.Certified D a μ t.row j R.v (1+u.v) L.v := by
  simp only [heated,Bool.and_eq_true] at h
  obtain ⟨⟨⟨hx,hy⟩,hp⟩,hb⟩ := h
  obtain ⟨ht,hu,hf⟩ := price_ok c.red.withinSite c.blue (positive u j) hx
  obtain ⟨hs,hv,hh⟩ := price_ok c.blue.withinSite c.red (positive u (!j)) hy
  let T : Test := ⟨_,_,_,_,mul_pos (positive u j) (exp_pos ((light t.row j:ℝ)/200)),
    mul_pos (positive u (!j)) (exp_pos ((light t.row (!j):ℝ)/200)),ht.range,hs.range⟩
  refine ⟨T,b.P.v,?_,ht,hs,b.P.nn,?_,?_⟩
  · cases j <;> simp only [Normal.Matches,T,factor,Bool.false_eq_true,↓reduceIte,
      Bool.not_false,Bool.not_true,firstT,light,scaled_eq,PairRow.t,PairRow.s,PairRow.z,
      Int.cast_neg,Nat.cast_ofNat,true_and,Q.add,Q.one,one_mul]
    all_goals constructor <;> first | (congr 1 ; ring1) | (congr 2 ; ring1)
  · have he := Q.lt_iff.mp hp
    simp only [Q.add,Q.mul,value,scaled_eq,Nat.cast_ofNat] at he
    unfold Normal.floorValue PairRow.bound
    linarith only [he]
  intro n
  obtain ⟨p⟩ := Budget.sound hb
  have er : Normal.rate R.v (1+u.v) = (R*(1+u)*(1+u)).v := by simp [Normal.rate]; ring
  rw [er]
  exact Heat.Window.small (T := T) (c.localLaw n) (c.bg n).2 ht hs hu hf hv hh p

def ceiling (x y : Site) (k l : Q) (j : Bool) :=
  (varianceCap x y k l j).le (scaled 459 100)

lemma context {r : PairRow} (c : Case D a μ x y k l i j) (hr : r.Valid) (hi : r.band = i)
    (h : ceiling x y k l j = true) :
    Nonempty (Normal.Context D a μ r j) := by
  subst i
  have he : V (marginal a μ j) ≤ 4.59 := by
    apply (c.cap j).1.trans
    have h' := Q.le_iff.mp h
    norm_num [scaled_eq] at h'
    linarith
  exact ⟨⟨c.limit,c.localLaw,c.bg,c.assoc,hr,c.law j,c.law (!j),c.lo.trans c.order,
    he,c.lo,c.hi,c.law.unit c.prices j,r.band.scale (c.law (!j)) c.hi
      (c.law.unit c.prices (!j))⟩⟩

def checkTest (x y : Site) (k l g : Q) (i : Band) (j : Bool) (t : Trial) (bs : List Budget) :=
  decide (t.i < pairs.length) && decide (t.row.band = i) &&
  match bs with
  | [] => original x y t j g
  | [b] => ceiling x y k l j && decide (t.row.value ≤ 90000000) && decide (t.row.i ≤ 15) &&
      heated x y t j (scaled 315 100) 0 0 b
  | [b,d] => ceiling x y k l j && decide (56000000 ≤ t.row.value) &&
      decide (t.row.value ≤ 89000000) && decide (t.row.i ≤ 13) &&
      heated x y t j (num 2) 0 0 b &&
      heated x y t j (scaled 315 100) (scaled 11 1000) (scaled 56 100) d
  | _ => false

theorem checkTest_ok {t : Trial} {g : Q} {bs : List Budget} (c : Case D a μ x y k l i j)
    (h : checkTest x y k l g i j t bs = true) : False := by
  simp only [checkTest,Bool.and_eq_true,decide_eq_true_eq] at h
  obtain ⟨⟨hm,hi⟩,h⟩ := h
  have hr : t.row.Valid := checked_fourier.pair _ (get_mem _ hm)
  split at h
  · exact original_ok c hr hi h
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨hc,hv⟩,hs⟩,hb⟩ := h
    obtain ⟨ctx⟩ := context c hr hi hc
    refine Normal.large_rate ctx ?_ ?_ ?_
    · unfold PairRow.bound
      have : (t.row.value:ℝ) ≤ 90000000 := by exact_mod_cast hv
      linarith
    · unfold PairRow.s
      have : (t.row.i:ℝ) ≤ 15 := by exact_mod_cast hs
      linarith
    · convert heated_ok c hb using 1 <;> norm_num [scaled_eq]
  · simp only [Bool.and_eq_true,decide_eq_true_eq] at h
    obtain ⟨⟨⟨⟨⟨hc,hl⟩,hv⟩,hs⟩,hb⟩,hd⟩ := h
    obtain ⟨ctx⟩ := context c hr hi hc
    refine Normal.paired_rate ctx ?_ ?_ ?_ ?_ ?_
    · unfold PairRow.bound
      have : (56000000:ℝ) ≤ t.row.value := by exact_mod_cast hl
      linarith
    · unfold PairRow.bound
      have : (t.row.value:ℝ) ≤ 89000000 := by exact_mod_cast hv
      linarith
    · unfold PairRow.s
      have : (t.row.i:ℝ) ≤ 13 := by exact_mod_cast hs
      linarith
    · convert heated_ok c hb using 1 <;> norm_num
    · convert heated_ok c hd using 1 <;> norm_num [scaled_eq]
  · contradiction

#print axioms checkTest_ok
end Heat.Schedule
