import Window.Constants

/-! Two Gaussian half-line tests suffice for a common support. -/
noncomputable section
namespace Heat.Split
open Real Set

def Pred (s t : ℝ) := (1-s^2)*t^2/2
def Fee (s t : ℝ) := (s*t)^2/2

def Tests (P : Set (ℝ × ℝ)) (V s : ℝ) :=
  ∀ t : ℝ, 0 < t → t ≤ 0.316 → ∀ a ∈ P, ∀ b ∈ P,
    ∃ p D : ℝ, 0.308 ≤ p ∧ p ≤ 0.31 ∧ 0.351*(1-s)*t ≤ D ∧ D ≤ 1-p ∧
    V*exp (-Fee s t)*exp (-Pred s t) ≤
      (p+D)*a.1+(1-p-D)*b.1+exp (-Pred s t)*(p*a.2+(1-p)*b.2) ∧
    V*exp (-Fee s t) ≤
      exp (Pred s t)*((1-p)*a.1+p*b.1)+(1-p-D)*a.2+(p+D)*b.2

lemma exp_bound {x : ℝ} (hx : 0 ≤ x) (ht : x ≤ 0.05) : exp x ≤ 1+1.04*x := by
  have hh := Real.exp_bound' hx (by linarith) (n := 2) (by norm_num)
  norm_num [Finset.sum_range_succ,Nat.factorial] at hh
  nlinarith only [hh,hx,mul_le_mul_of_nonneg_right ht hx]

variable {r : Range} {V s l u v p D t : ℝ}

lemma approx (hs : 0 ≤ s) (hs' : s ≤ 0.3) (ht : 0 < t) (ht' : t ≤ 0.316) :
    0 ≤ Pred s t ∧ exp (Pred s t) ≤ 1+1.04*Pred s t ∧
    1-Pred s t ≤ exp (-Pred s t) ∧ exp (-Pred s t) ≤ 1 ∧
    1-Fee s t ≤ exp (-Fee s t) := by
  have hp : 0 ≤ Pred s t := by
    unfold Pred
    exact div_nonneg (mul_nonneg (by nlinarith) (sq_nonneg _)) (by norm_num)
  have hu : Pred s t ≤ 0.05 := by
    unfold Pred
    nlinarith [mul_nonneg (sq_nonneg s) (sq_nonneg t)]
  exact ⟨hp,exp_bound hp hu,by linarith [add_one_le_exp (-Pred s t)],
    exp_le_one_iff.mpr (by linarith),by linarith [add_one_le_exp (-Fee s t)]⟩

set_option maxHeartbeats 800000

lemma short (h : r.Data V s l u v) (ht : t = r.σ s u v) (hv : v ≤ u)
    (hp : 0.308 ≤ p) (hp' : p ≤ 0.31) (hd : 0.351*(1-s)*t ≤ D) (hd' : D ≤ 1-p)
    {c d : ℝ} (hc : c ≤ l+v+r.j v*v^2) (hd₂ : d ≤ V-l+u+r.k*u^2)
    (test : V*exp (-Fee s t)*exp (-Pred s t) ≤
      (p+D)*(l-u)+(1-p-D)*c+exp (-Pred s t)*(p*d+(1-p)*(V-l-v))) : False := by
  subst t
  let t := r.σ s u v
  obtain ⟨ht,ht',_,hs',hk,hj,_⟩ := Range.params h
  obtain ⟨hn,_,he,hf,hg⟩ := approx h.sl hs' ht ht'
  have hV : 0 ≤ V := by linarith [h.hu,h.ul,h.vl,h.hv]
  have hz : 0 ≤ 1-s := by linarith
  have hD : 0 ≤ D := (by positivity : 0 ≤ 0.351*(1-s)*r.σ s u v).trans hd
  have hpp : 0 ≤ p := by linarith
  have he' := (exp_pos (-Pred s t)).le
  have h1 := mul_le_mul_of_nonneg_left hc (sub_nonneg.mpr hd')
  have h2 := mul_le_mul_of_nonneg_left hd₂ (mul_nonneg he' hpp)
  have h3 := mul_le_mul_of_nonneg_right hf
    (show 0 ≤ p*r.k*u^2 by positivity)
  have h4 := mul_nonneg hD (show 0 ≤ r.j v*v^2 by positivity)
  have h5 := mul_le_mul_of_nonneg_left hg (mul_nonneg hV he')
  have h6 := mul_le_mul_of_nonneg_left hf (show 0 ≤ V*Fee s t by unfold Fee; positivity)
  have hy : 0 ≤ l-p*u+(1-p)*v := by
    linarith only [h.ul,mul_nonneg (by linarith : 0 ≤ 1-p) h.hu.le,
      mul_nonneg (by linarith : 0 ≤ 1-p) h.hv.le]
  have h7 := mul_le_mul_of_nonneg_right he hy
  have h8 := mul_le_mul_of_nonneg_right hd (add_pos h.hu h.hv).le
  have z := Range.small_cost h (p := 1-p) (by linarith) (by linarith) hv
  unfold Range.toll at z
  unfold Pred Fee at *
  unfold t at *
  linarith only [h1,h2,h3,h4,h5,h6,h7,h8,z,test]

lemma long (h : r.Data V s l u v) (ht : t = r.σ s u v) (hu : u ≤ v)
    (hp : 0.308 ≤ p) (hp' : p ≤ 0.31) (hd : 0.351*(1-s)*t ≤ D) (hd' : D ≤ 1-p)
    {c d : ℝ} (hc : c ≤ l+v+r.j v*v^2) (hd₂ : d ≤ V-l+u+r.k*u^2)
    (test : V*exp (-Fee s t) ≤
      exp (Pred s t)*((1-p)*(l-u)+p*c)+(1-p-D)*d+(p+D)*(V-l-v)) : False := by
  subst t
  let t := r.σ s u v
  obtain ⟨ht,ht',_,hs',hk,hj,_⟩ := Range.params h
  obtain ⟨hn,he,_,_,hg⟩ := approx h.sl hs' ht ht'
  have hV : 0 ≤ V := by linarith [h.hu,h.ul,h.vl,h.hv]
  have hz : 0 ≤ 1-s := by linarith
  have hD : 0 ≤ D := (by positivity : 0 ≤ 0.351*(1-s)*r.σ s u v).trans hd
  have hpp : 0 ≤ p := by linarith
  have he' := (exp_pos (Pred s t)).le
  have h1 := mul_le_mul_of_nonneg_left hc (mul_nonneg he' hpp)
  have h2 := mul_le_mul_of_nonneg_left hd₂ (sub_nonneg.mpr hd')
  have h3 := mul_nonneg hD (show 0 ≤ r.k*u^2 by positivity)
  have h4 := mul_le_mul_of_nonneg_left hg hV
  have h5 := mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hn))
    (mul_nonneg (by linarith : 0 ≤ 1-p) h.hu.le)
  have h6 := mul_le_mul_of_nonneg_right he
    (show 0 ≤ l+p*(v+r.j v*v^2) by have := h.hu.trans_le h.ul; have := h.hv; positivity)
  have h7 := mul_le_mul_of_nonneg_right hd (add_pos h.hu h.hv).le
  have z := Range.large_cost h hp hp' hu
  unfold Range.toll at z
  unfold Pred Fee at *
  unfold t at *
  linarith only [h1,h2,h3,h4,h5,h6,h7,z,test]

theorem separate {P : Set (ℝ × ℝ)} (hp : Proper P V) (hg : Tests P V s)
    (hr : Valid r) (hV : V ≤ r.bound) (hs : 0 ≤ s) (hs' : s ≤ r.cap) :
    Separate P V r.rate r.slope := by
  rintro l hl ⟨b,hb,x',y',hx',hy',he',hd'⟩ ⟨a,ha,x,y,hx,hy,he,hd⟩
  have hR := Range.rate_pos hr
  have hf := failure (l := l) (b := V-l) (c := a.1) (d := a.2) hR hy
    (show y < x from he) (by linarith only [(hp a ha).2.2]) hd
  have hi := failure (l := V-l) (b := l) (c := b.2) (d := b.1) hR hx'
    (show x' < y' from he') (by linarith only [(hp b hb).2.2])
    (by rw [tax_symm y' x']; linarith only [hd'])
  let u := l-a.1
  let v := V-l-b.2
  have h : r.Data V s l u v :=
    ⟨hr,hV,hs,hs',hl.2,hf.1,hi.1,sub_le_self _ (hp _ ha).1,sub_le_self _ (hp _ hb).2.1⟩
  have hm := hf.2 _ (Range.quad hr hf.1.le (h.ul.trans hl.2))
  have hn := hi.2 _ (Range.quad' hr hi.1.le (h.vl.trans ((sub_le_self V hl.1).trans hV)))
  obtain ⟨ht,ht',_⟩ := Range.params h
  obtain ⟨p,D,hp₁,hp₂,hD,hD',h₁,h₂⟩ := hg _ ht ht' a ha b hb
  have ea : a.1 = l-u := by unfold u; ring
  have eb : b.2 = V-l-v := by unfold v; ring
  conv at h₁ => rhs; rw [ea,eb]
  conv at h₂ => rhs; rw [ea,eb]
  rcases le_total v u with hle|hle
  · exact short h rfl hle hp₁ hp₂ hD hD' hn.le hm.le h₁
  exact long h rfl hle hp₁ hp₂ hD hD' hn.le hm.le h₂

theorem global {P : Set (ℝ × ℝ)} (hp : Proper P V) (hg : Tests P V s)
    (hv : 0 ≤ V) (hV : V ≤ 0.9) (hs : 0 ≤ s) (hs' : s ≤ 0.3) :
    ∃ l ∈ Icc (0:ℝ) V, Pass P V 3.15 l := by
  have h := separate (r := full) hp hg (Or.inl rfl) hV hs hs'
  exact exists_pass hp hv (by norm_num) fun x hx => h x ⟨hx.1,hx.2.trans hV⟩

theorem two_rates {P : Set (ℝ × ℝ)} (hp : Proper P V) (hg : Tests P V s)
    (hv : 0.56 ≤ V) (hV : V ≤ 0.89) (hs : 0 ≤ s) (hs' : s ≤ 0.26) :
    (∃ l ∈ Icc (0:ℝ) 0.56, Pass P V 2 l) ∨
    (∃ l ∈ Icc (0.56:ℝ) V, Pass P V 3.15 l) := by
  have h := separate (r := full) hp hg (Or.inl rfl)
    (show V ≤ 0.9 by linarith) hs (show s ≤ 0.3 by linarith)
  exact alternatives hp hv (separate (r := low) hp hg (Or.inr rfl) hV hs hs')
    (fun x hx => h x ⟨hx.1,show x ≤ 0.9 by linarith [hx.2]⟩)

#print axioms Heat.Split.global
#print axioms Heat.Split.two_rates
end Heat.Split
