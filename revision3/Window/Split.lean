import Window.Mixture

/-! A common quadratic support for all assignments of the regular pair. -/
noncomputable section
namespace Heat.Split
open Set

def tax (x y : ℝ) := (x-1)^2+(y-1)^2-1.75*(x-1)*(y-1)

lemma tax_symm (x y : ℝ) : tax x y = tax y x := by unfold tax; ring
lemma tax_nn (x y : ℝ) : 0 ≤ tax x y := by
  unfold tax
  linarith only [sq_nonneg (x-1),sq_nonneg (y-1),sq_nonneg (x-y)]

variable {V l b u v x y k c d R : ℝ}

/-- The matrix of the penalty has eigenvalues 1/8 and 15/8. -/
lemma square (hr : 0 < R) (hk : 1+k*u+4*k^2*u^2 ≤ 3.75*R*k) (x y : ℝ) :
    u*(x-y)-k*u^2*y ≤ R*tax x y := by
  apply (mul_le_mul_iff_right₀ (show 0 < 15*R by positivity)).mp
  unfold tax
  linarith only [mul_le_mul_of_nonneg_right hk (sq_nonneg u),
    sq_nonneg (R*(x+y-2)+4*k*u^2),
    sq_nonneg (15*R*(x-y)-4*(2*u+k*u^2))]

lemma failure (hr : 0 < R) (hy : 0 < y) (hxy : y < x) (hs : l+b ≤ c+d)
    (h : x*c+y*d < x*l+y*b-R*tax x y) :
    0 < l-c ∧ ∀ k : ℝ, 1+k*(l-c)+4*k^2*(l-c)^2 ≤ 3.75*R*k →
      d < b+(l-c)+k*(l-c)^2 := by
  constructor
  · by_contra! he
    linarith only [mul_le_mul_of_nonneg_left hs hy.le,
      mul_nonneg (sub_nonneg.mpr hxy.le) (show 0 ≤ c-l by linarith only [he]),
      mul_nonneg hr.le (tax_nn x y),h]
  · intro k hk
    by_contra! he
    linarith only [h,mul_le_mul_of_nonneg_left he hy.le,square hr hk x y]

def Pass (P : Set (ℝ × ℝ)) (V R l : ℝ) :=
  ∀ z ∈ P, ∀ x y : ℝ, 0 < x → 0 < y →
    x*l+y*(V-l)-R*tax x y ≤ x*z.1+y*z.2

def Bad (P : Set (ℝ × ℝ)) (V R : ℝ) (s : Bool) : Set ℝ :=
  {l | ∃ z ∈ P, ∃ x y : ℝ, 0 < x ∧ 0 < y ∧ (if s then y < x else x < y) ∧
    x*z.1+y*z.2 < x*l+y*(V-l)-R*tax x y}

variable {P : Set (ℝ × ℝ)} {s : Bool}

lemma bad_open : IsOpen (Bad P V R s) := by
  apply isOpen_iff_forall_mem_open.mpr
  rintro l ⟨z,hz,x,y,hx,hy,hxy,h⟩
  refine ⟨{a : ℝ | x*z.1+y*z.2 < x*a+y*(V-a)-R*tax x y},
    fun a ha => ⟨z,hz,x,y,hx,hy,hxy,ha⟩,?_,h⟩
  exact isOpen_lt continuous_const (by fun_prop)

lemma bad_mono {S : ℝ} (he : R ≤ S) : Bad P V S s ⊆ Bad P V R s := by
  rintro l ⟨z,hz,x,y,hx,hy,hxy,h⟩
  exact ⟨z,hz,x,y,hx,hy,hxy,h.trans_le (sub_le_sub_left
    (mul_le_mul_of_nonneg_right he (tax_nn x y)) _)⟩

def Proper (P : Set (ℝ × ℝ)) (V : ℝ) :=
  ∀ z ∈ P, 0 ≤ z.1 ∧ 0 ≤ z.2 ∧ V ≤ z.1+z.2

lemma bad_cases (hp : Proper P V) (hr : 0 < R) (h : ¬Pass P V R l) :
    l ∈ Bad P V R false ∪ Bad P V R true := by
  unfold Pass at h
  push Not at h
  obtain ⟨z,hz,x,y,hx,hy,hlt⟩ := h
  rcases lt_trichotomy x y with h|rfl|h
  · exact Or.inl ⟨z,hz,x,y,hx,hy,h,hlt⟩
  · linarith only [hlt,mul_le_mul_of_nonneg_left (hp z hz).2.2 hx.le,
      mul_nonneg hr.le (tax_nn x x)]
  · exact Or.inr ⟨z,hz,x,y,hx,hy,h,hlt⟩

lemma left (hp : Proper P V) (hr : 0 < R) : 0 ∉ Bad P V R true := by
  rintro ⟨z,hz,x,y,hx,hy,hxy,h⟩
  have ha := hp z hz
  have h1 := failure (l := 0) (b := V-0) hr hy (show y < x from hxy)
    (by simpa using ha.2.2) h
  linarith only [h1.1,ha.1]

lemma right (hp : Proper P V) (hr : 0 < R) : V ∉ Bad P V R false := by
  rintro ⟨z,hz,x,y,hx,hy,hxy,h⟩
  have ha := hp z hz
  have hh := failure (c := z.2) (d := z.1) (l := V-V) (b := V) hr hx
    (show x < y from hxy) (by linarith only [ha.2.2]) (by
      rw [tax_symm y x]; linarith only [h])
  linarith only [hh.1,ha.2.1]

def Separate (P : Set (ℝ × ℝ)) (V R L : ℝ) :=
  ∀ l ∈ Icc (0:ℝ) L, l ∈ Bad P V R false → l ∈ Bad P V R true → False

lemma interval (hp : Proper P V) (hr : 0 < R) {a L : ℝ} (ha : 0 ≤ a) (hl : a ≤ L)
    (h : Separate P V R L) (hn : a ∉ Bad P V R true)
    (he : ¬∃ l ∈ Icc a L, Pass P V R l) : L ∈ Bad P V R false := by
  have cover : Icc a L ⊆ Bad P V R false ∪ Bad P V R true :=
    fun x hx => bad_cases hp hr fun e => he ⟨x,hx,e⟩
  have hx : a ∈ Icc a L := ⟨le_rfl,hl⟩
  have hy : L ∈ Icc a L := ⟨hl,le_rfl⟩
  by_contra no
  obtain ⟨l,hll,h₁,h₂⟩ := isPreconnected_Icc _ _ bad_open bad_open cover
    ⟨a,hx,(cover hx).resolve_right hn⟩ ⟨L,hy,(cover hy).resolve_left no⟩
  exact h l ⟨ha.trans hll.1,hll.2⟩ h₁ h₂

lemma exists_pass (hp : Proper P V) (hv : 0 ≤ V) (hr : 0 < R)
    (hs : Separate P V R V) : ∃ l ∈ Icc (0:ℝ) V, Pass P V R l := by
  by_contra no
  exact right hp hr (interval hp hr le_rfl hv hs (left hp hr) no)

lemma alternatives (hp : Proper P V) (hv : 0.56 ≤ V)
    (hl : Separate P V 2 0.56) (hh : Separate P V 3.15 V) :
    (∃ l ∈ Icc (0:ℝ) 0.56, Pass P V 2 l) ∨
    (∃ l ∈ Icc (0.56:ℝ) V, Pass P V 3.15 l) := by
  by_cases he : ∃ l ∈ Icc (0:ℝ) 0.56, Pass P V 2 l
  · exact Or.inl he
  right
  have ht := interval hp (by norm_num : (0:ℝ)<2) le_rfl (by norm_num) hl
    (left hp (by norm_num)) he
  have hn : (0.56:ℝ) ∉ Bad P V 3.15 true :=
    fun h => hl _ ⟨by norm_num,le_rfl⟩ ht (bad_mono (by norm_num : (2:ℝ)≤3.15) h)
  by_contra no
  exact right hp (by norm_num) (interval hp (by norm_num) (by norm_num) hv hh hn no)

#print axioms alternatives
end Heat.Split
