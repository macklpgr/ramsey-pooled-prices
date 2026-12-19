import Window.Split

/-! Constants for the two orientations of the Gaussian split. -/
noncomputable section
namespace Heat.Split

structure Range where
  rate : ℝ
  bound : ℝ
  slope : ℝ
  cap : ℝ
  step : ℝ
  k : ℝ

def full : Range := ⟨3.15,0.9,0.9,0.3,0.18,0.095⟩
def low : Range := ⟨2,0.89,0.56,0.26,0.26,0.149⟩
def Valid (r : Range) := r = full ∨ r = low

namespace Range
variable {r : Range} {V s l u v : ℝ}

def j (r : Range) (v : ℝ) := if v ≤ r.slope then r.k else (0.165:ℝ)

structure Data (r : Range) (V s l u v : ℝ) : Prop where
  valid : Valid r
  top : V ≤ r.bound
  sl : 0 ≤ s
  sh : s ≤ r.cap
  hl : l ≤ r.slope
  hu : 0 < u
  hv : 0 < v
  ul : u ≤ l
  vl : v ≤ V-l

lemma rate_pos (h : Valid r) : 0 < r.rate := by
  rcases h with rfl|rfl <;> norm_num [full,low]

lemma quad (h : Valid r) (hu : 0 ≤ u) (hl : u ≤ r.slope) :
    1+r.k*u+4*r.k^2*u^2 ≤ 3.75*r.rate*r.k := by
  have he : u^2 ≤ r.slope^2 := pow_le_pow_left₀ hu hl 2
  rcases h with rfl|rfl <;> norm_num [full,low] at * <;> linarith

lemma quad' (h : Valid r) (hv : 0 ≤ v) (hl : v ≤ r.bound) :
    1+r.j v*v+4*(r.j v)^2*v^2 ≤ 3.75*r.rate*r.j v := by
  unfold j
  split
  · exact quad h hv ‹_›
  · have he := pow_le_pow_left₀ hv hl 2
    rcases h with rfl|rfl <;> norm_num [full,low] at * <;> linarith

def σ (r : Range) (s u v : ℝ) := r.step*(u+v)/(1-s)

lemma params (h : Data r V s l u v) :
    0 < r.σ s u v ∧ r.σ s u v ≤ 0.316 ∧ (1-s)*r.σ s u v = r.step*(u+v) ∧
    s ≤ 0.3 ∧ 0 < r.k ∧ 0 < r.j v ∧ 0 < r.step := by
  obtain ⟨h,hV,hs,hs',hl,hu,hv,hul,hvl⟩ := h
  have he : s ≤ 0.3 := by rcases h with rfl|rfl <;> norm_num [full,low] at hs' <;> linarith
  have ht : 0 < r.step := by rcases h with rfl|rfl <;> norm_num [full,low]
  have hk : 0 < r.k := by rcases h with rfl|rfl <;> norm_num [full,low]
  have hj : 0 < r.j v := by unfold j; split <;> first | assumption | norm_num
  have hd : 0 < 1-s := by linarith
  unfold σ
  refine ⟨div_pos (by positivity) hd,(div_le_iff₀ hd).mpr ?_,
    mul_div_cancel₀ _ hd.ne',he,hk,hj,ht⟩
  rcases h with rfl|rfl <;> norm_num [full,low] at * <;> linarith

lemma corners {a b m : ℝ} (_h : 0 ≤ u) (hv : 0 ≤ v) (hle : v ≤ u)
    (hm : 0 ≤ m) (ha : a ≤ m) (hb : b ≤ 3*m) :
    a*u^2+b*v^2 ≤ m*(u+v)^2 := by
  linarith only [mul_le_mul_of_nonneg_right ha (sq_nonneg u),
    mul_le_mul_of_nonneg_right hb (sq_nonneg v),
    mul_nonneg (mul_nonneg hm hv) (sub_nonneg.mpr hle)]

def toll (r : Range) (s V L u v : ℝ) :=
  V*(s*r.σ s u v)^2/2 + ((1-s^2)*(r.σ s u v)^2/2)*L

lemma toll_bound (h : Data r V s l u v) {L : ℝ} (hn : 0 ≤ L) :
    r.toll s V L u v ≤
    (r.bound*(r.cap/(1-r.cap))^2/2+(1+r.cap)/(1-r.cap)/2*L)*r.step^2*(u+v)^2 := by
  have hs := h.sl
  have hd : 0 < 1-s := by linarith [(params h).2.2.2.1]
  have hc : 0 < 1-r.cap := by
    rcases h.valid with he|he <;> rw [he] <;> norm_num [full,low]
  have hv := h.hu.trans_le (h.ul.trans (by linarith [h.vl,h.hv] : l ≤ V))
  have hr := h.sh
  have hh := h.top
  calc
    _ = (V*(s/(1-s))^2/2+(1+s)/(1-s)/2*L)*r.step^2*(u+v)^2 := by
      unfold toll σ
      field_simp
      ring
    _ ≤ _ := by gcongr <;> linarith

lemma small_cost (h : Data r V s l u v) {p : ℝ} (hp : 0.69 ≤ p) (hp' : p ≤ 0.692)
    (hvu : v ≤ u) :
    r.toll s V (l-(1-p)*u+p*v) u v + (1-p)*r.k*u^2+p*r.j v*v^2 <
      0.351 * (1-s)*r.σ s u v*(u+v) := by
  have ⟨_,_,he,_,hk,hj,_⟩ := params h
  have hu := h.hu
  have hv := h.hv
  have hu' := h.ul
  have hv' := h.vl
  have hl := h.hl
  have hV := h.top
  have hb : 0.692*r.j v ≤ 3*(0.31*r.k) := by
    have he : v ≤ r.slope := hvu.trans (hu'.trans hl)
    rw [j,ite_eq_left he]; linarith only [hk]
  have hc := corners hu.le hv.le hvu (by positivity : 0 ≤ 0.31*r.k)
    (mul_le_mul_of_nonneg_right (show 1-p ≤ 0.31 by linarith) hk.le)
    ((mul_le_mul_of_nonneg_right hp' hj.le).trans hb)
  have hn : 0 ≤ l-(1-p)*u+p*v := by
    linarith only [hu',mul_nonneg (by linarith : 0 ≤ p) hu.le,
      mul_nonneg (by linarith : 0 ≤ p) hv.le]
  have hm : l-(1-p)*u+p*v ≤ r.slope+0.384*(r.bound-r.slope) := by
    linarith only [mul_le_mul_of_nonneg_right hp' (add_pos hu hv).le,hvu,hv',hl,hV]
  have ht := toll_bound h hn
  have hq : 0 < (u+v)^2 := by positivity
  rw [mul_assoc (0.351:ℝ) (1-s),he]
  rcases h.valid with hr|hr <;> rw [hr] at ht hm hc ⊢ <;>
    norm_num [full,low] at ht hm hc ⊢ <;>
    linarith only [ht,hc,hq,mul_le_mul_of_nonneg_right hm hq.le]


lemma large_cost (h : Data r V s l u v) {p : ℝ} (hp : 0.308 ≤ p) (hp' : p ≤ 0.31)
    (huv : u ≤ v) :
    r.toll s V (1.04*(l+p*(v+r.j v*v^2))) u v +
      (1-p)*r.k*u^2+p*r.j v*v^2 < 0.351 * (1-s)*r.σ s u v*(u+v) := by
  have ⟨_,_,he,_,hk,hj,_⟩ := params h
  have hu := h.hu
  have hv := h.hv
  have hu' := h.ul
  have hv' := h.vl
  have hl := h.hl
  have hV := h.top
  have hb : 0.692*r.k ≤ 3*(0.31*r.j v) := by
    rcases h.valid with hr|hr <;> rw [hr] <;> unfold j <;> split <;> norm_num [full,low]
  have hc := corners hv.le hu.le huv (by positivity : 0 ≤ 0.31*r.j v)
    (mul_le_mul_of_nonneg_right hp' hj.le)
    ((mul_le_mul_of_nonneg_right (by linarith : 1-p ≤ 0.692) hk.le).trans hb)
  have hll : 0 < l := hu.trans_le hu'
  have hpp : 0 < p := by linarith
  have ht := toll_bound h (by positivity : 0 ≤ 1.04*(l+p*(v+r.j v*v^2)))
  have hq : 0 < (u+v)^2 := by positivity
  have hy := mul_le_mul_of_nonneg_right hp' (by positivity : 0 ≤ v+r.j v*v^2)
  rw [mul_assoc (0.351:ℝ) (1-s),he]
  by_cases hjv : v ≤ r.slope
  · have hm : 1.04*(l+p*(v+r.j v*v^2)) ≤
        1.04*(r.slope+0.31*(1+r.k*r.slope)*(r.bound-r.slope)) := by
      have hz := mul_le_mul_of_nonneg_right hjv hv.le
      rw [j,ite_eq_left hjv] at hy ⊢
      rcases h.valid with hr|hr <;> rw [hr] at hy hz hl hV ⊢ <;>
        norm_num [full,low] at hy hz hl hV ⊢ <;> linarith only [hy,hz,hV,hl,hv']
    rw [j,ite_eq_left hjv] at ht hm hc ⊢
    rcases h.valid with hr|hr <;> rw [hr] at ht hm hc ⊢ <;>
      norm_num [full,low] at ht hm hc ⊢ <;>
      linarith only [ht,hc,hq,mul_le_mul_of_nonneg_right hm hq.le]
  · have hr : r = low := by
      rcases h.valid with hr|hr
      · rw [hr] at hV hjv
        norm_num [full] at hV hjv
        linarith
      exact hr
    have hm : 1.04*(l+p*(v+r.j v*v^2)) ≤ 1.04*(0.33+0.31*(1+0.165*0.89)*0.56) := by
      rw [j,ite_eq_right hjv] at hy ⊢
      rw [hr] at hV hjv
      norm_num [low] at hV hjv
      linarith only [hy,hV,hv',hjv,
        mul_le_mul_of_nonneg_right (by linarith : v ≤ 0.89) hv.le]
    rw [j,ite_eq_right hjv] at ht hm hc ⊢
    rw [hr] at ht hc ⊢
    norm_num [low] at ht hm hc ⊢
    linarith only [ht,hc,hq,mul_le_mul_of_nonneg_right hm hq.le]

#print axioms small_cost
#print axioms large_cost
end Range
end Heat.Split
