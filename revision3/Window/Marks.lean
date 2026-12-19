import Subthree.Local

/-! Deterministic mark estimates for the compensated mixtures. -/
noncomputable section
namespace Heat.Marks
open Real Subthree.Poisson

/-- Half of the squared perturbation of intensity at a single mark. -/
def loss (z G : ℝ) := exp G * (1 - exp (z-G))^2 / 2

lemma phi_quad {x : ℝ} (hx : 0 ≤ x) : x^2/2 ≤ φ x := by
  have h := Real.sum_le_exp_of_nonneg hx 3
  norm_num [Finset.sum_range_succ, Nat.factorial] at h
  unfold φ
  linarith

lemma exp_neg {x : ℝ} (hx : 0 ≤ x) : exp (-x) ≤ 1 - x + x^2/2 := by
  have h := phi_quad hx
  unfold φ at h
  rw [Real.exp_neg, inv_le_iff_one_le_mul₀ (exp_pos x)]
  have h' : 0 ≤ 1 - x + x^2/2 := by nlinarith [sq_nonneg (x-1)]
  nlinarith only [mul_le_mul_of_nonneg_right h h', sq_nonneg (x^2)]

lemma loss_le_cosh {z G : ℝ} (hz : 0 ≤ z) (hzG : z ≤ G) :
    loss z G ≤ cosh G - 1 := by
  have hi : exp (z-G) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  have lo : exp (-G) ≤ exp (z-G) := Real.exp_le_exp.mpr (by linarith)
  calc
    loss z G ≤ loss 0 G := by
      unfold loss
      rw [zero_sub]
      gcongr
    _ = cosh G - 1 := by
      rw [loss, zero_sub, Real.cosh_eq, Real.exp_neg]
      field_simp
      ring

lemma loss_le_phi {z G : ℝ} (hz : 0 ≤ z) (hzG : z ≤ G) :
    loss z G ≤ φ G := by
  have h := loss_le_cosh hz hzG
  rw [Real.cosh_eq] at h
  have hl := phi_quad (hz.trans hzG)
  unfold φ at *
  linarith [exp_neg (hz.trans hzG)]

lemma twice_loss_le {z G : ℝ} (hz : 0 ≤ z) (hzG : z ≤ G) :
    2 * loss z G ≤ φ G + G^2/2 := by
  have h := loss_le_cosh hz hzG
  rw [Real.cosh_eq] at h
  unfold φ
  linarith [exp_neg (hz.trans hzG)]

lemma cross_phi {s G b : ℝ} (hs : 0 ≤ s) (hG : 0 ≤ G) (hb : s*G ≤ b) :
    s^2*(G^2/2) ≤ φ b := by
  calc
    _ = (s*G)^2/2 := by ring
    _ ≤ φ b := (phi_quad (mul_nonneg hs hG)).trans (φ_inc (mul_nonneg hs hG) hb)

/-- For the first off-diagonal test take x' = x+t*z, b = z+s*x,
    X = F_blue and Y = d*F_red. This form also allows t nonzero. -/
theorem asymmetric {z x' b s X Y : ℝ}
    (hz : 0 ≤ z) (hzb : z ≤ b) (hs : 0 ≤ s) (hb : s*x' ≤ b)
    (hY : 0 ≤ Y) (hlo : Y*s^2 ≤ X) (hhi : X ≤ Y*(1-s^2)) :
    (X+Y*s^2)*loss z (max x' b) ≤ X*φ x' + Y*φ b := by
  have hsn := mul_nonneg hY (sq_nonneg s)
  have hX := hsn.trans hlo
  rcases le_total x' b with hl|hr
  · rw [max_eq_right hl]
    have hn := mul_nonneg hX (φ_nn x')
    have hp : X+Y*s^2 ≤ Y := by linarith
    exact (mul_le_mul_of_nonneg_left (loss_le_phi hz hzb) (add_nonneg hX hsn)).trans
      ((mul_le_mul_of_nonneg_right hp (φ_nn b)).trans (le_add_of_nonneg_left hn))
  · rw [max_eq_left hr]
    have h₁ := mul_le_mul_of_nonneg_left (loss_le_phi hz (hzb.trans hr)) (sub_nonneg.mpr hlo)
    have h₂ := mul_le_mul_of_nonneg_left (twice_loss_le hz (hzb.trans hr)) hsn
    have h₃ := mul_le_mul_of_nonneg_left (cross_phi hs (hz.trans (hzb.trans hr)) hb) hY
    linarith only [h₁, h₂, h₃]

/-- Pointwise Hellinger bound. The mixed term can be dropped after
    integration when two mean-one density ratios have nonnegative covariance. -/
theorem hellinger {a b : ℝ} (ha : 0 ≤ a) (hb : 0 ≤ b) :
    (√a - √b)^2 ≤ (a-1)^2 + (b-1)^2 - (a-1)*(b-1) := by
  have hab : (√a*√b)^2 = a*b := by rw [mul_pow, Real.sq_sqrt ha, Real.sq_sqrt hb]
  have haa := Real.sq_sqrt ha
  have hbb := Real.sq_sqrt hb
  have hs : 2*(√a*√b) ≤ a+b := by
    nlinarith only [haa,hbb,sq_nonneg (√a - √b)]
  have hn := mul_nonneg (Real.sqrt_nonneg a) (Real.sqrt_nonneg b)
  rcases le_total (2*(√a*√b)) 1 with h|h
  · nlinarith only [haa,hbb,hab,sq_nonneg (a+b-1),mul_le_mul_of_nonneg_right h hn,hn]
  · have hl := pow_le_pow_left₀ (sub_nonneg.mpr h) (sub_le_sub hs (le_refl (1:ℝ))) 2
    nlinarith only [haa,hbb,hab,hl,sq_nonneg (√a*√b-1)]


private lemma endpoints {p q r G : ℝ} (hp : 0 ≤ p) (hq : q^2 = p)
    (hl : 2*q ≤ r) (hh : r ≤ 1+p) (h₁ : G ≤ 2*q-2)
    (h₂ : 2*p*G ≤ p^2-1) : r^2 ≤ 2*p*(r-G) := by
  rcases le_total r p with h|h
  · have ht : 0 ≤ 2*p-r-2*q := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hl) ht, mul_le_mul_of_nonneg_left h₁ hp, hq]
  · have ht : 0 ≤ r+1-p := by linarith
    linarith only [mul_nonneg (sub_nonneg.mpr hh) ht, h₂]

/-- Sharp joint estimate, applicable for every pair of cross coefficients
    in [0,1] and both the pure and interpolated reference intensities. -/
theorem common {x y G : ℝ} (hx : 0 ≤ x) (hxG : x ≤ G)
    (hyG : y ≤ G) (hG : G ≤ x+y) :
    loss x G + loss y G ≤ φ G := by
  have hG₀ := hx.trans hxG
  have hmn : loss y G ≤ loss (G-x) G := by
    have h₁ : exp (y-G) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
    have h₂ : exp (G-x-G) ≤ exp (y-G) := Real.exp_le_exp.mpr (by linarith)
    unfold loss
    gcongr
  refine (add_le_add (le_refl _) hmn).trans ?_
  have hp := Real.exp_pos G
  have hxy : exp x * exp (G-x) = exp G := by rw [← Real.exp_add]; ring_nf
  have hq : exp (G/2)^2 = exp G := by rw [sq, ← Real.exp_add]; ring_nf
  have hl : 2*exp (G/2) ≤ exp x + exp (G-x) := by
    have h (u : ℝ) : exp (G/2)*(u-G/2+1) ≤ exp u := by
      have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-G/2)) (exp_pos (G/2)).le
      rwa [← Real.exp_add, show G/2+(u-G/2) = u by ring] at e
    linarith only [h x, h (G-x)]
  have hh : exp x + exp (G-x) ≤ 1+exp G := by
    have t := mul_nonneg (sub_nonneg.mpr (one_le_exp_iff.mpr hx))
      (sub_nonneg.mpr (one_le_exp_iff.mpr (sub_nonneg.mpr hxG)))
    linarith only [t,hxy]
  have h₁ : G ≤ 2*exp (G/2)-2 := by linarith [Real.add_one_le_exp (G/2)]
  have h₂ : 2*exp G*G ≤ exp G^2-1 := by
    have hh := phi_quad hG₀
    unfold φ at hh
    have h : 2*G ≤ exp G-exp (-G) := by linarith only [hh, exp_neg hG₀]
    have e : exp G * exp (-G) = 1 := by rw [← Real.exp_add, add_neg_cancel, exp_zero]
    linarith only [mul_le_mul_of_nonneg_left h hp.le,e]
  have h := endpoints hp.le hq hl hh h₁ h₂
  unfold loss φ
  rw [Real.exp_sub, Real.exp_sub]
  field_simp
  linarith only [h, hxy]

/-- A weighted mean of the intensities pays for its own Poisson cost. -/
theorem mixture_phi {x b G d : ℝ} (hd : 0 ≤ d) (h₁ : d ≤ 1)
    (hG : exp G = (1-d)*exp x+d*exp b) :
    φ G ≤ (1-d)*φ x+d*φ b := by
  have h (u : ℝ) : exp G*(u-G+1) ≤ exp u := by
    have e := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (u-G)) (exp_pos G).le
    rwa [← Real.exp_add, show G+(u-G) = u by ring] at e
  have hl : (1-d)*x+d*b ≤ G := by
    apply le_of_mul_le_mul_left _ (exp_pos G)
    linarith only [mul_le_mul_of_nonneg_left (h x) (sub_nonneg.mpr h₁),
      mul_le_mul_of_nonneg_left (h b) hd, hG]
  unfold φ
  linarith only [hl,hG]


/-- Contribution from a maximizing colour at interpolated intensity. -/
lemma weighted_phi {x b G d U F : ℝ} (hd : 0 ≤ d) (h₁ : d ≤ 1)
    (hu : 0 ≤ U) (hf : U ≤ F) (hG : exp G = (1-d)*exp x+d*exp b) :
    U*φ G ≤ (1-d)*U*φ x + d*F*φ b := by
  linarith only [mul_le_mul_of_nonneg_left (mixture_phi hd h₁ hG) hu,
    mul_le_mul_of_nonneg_right hf (mul_nonneg hd (φ_nn b))]

/-- Different savings in the two colours, off.md §2. Here x denotes
    the red jump, y the blue jump and s the red cross coefficient. -/
theorem two_colour {x y b c G d e U V F H s p : ℝ}
    (hx : 0 ≤ x) (hxG : x ≤ G) (hyG : y ≤ G) (hG : G ≤ x+y)
    (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hs : 0 ≤ s) (hb : s*G ≤ b)
    (hf : U ≤ F) (hh : V ≤ H) (hp : 0 ≤ p)
    (hv : p ≤ V) (hu : V+p ≤ U) (hc : p ≤ d*F*s^2)
    (hmax : exp G = max ((1-d)*exp x+d*exp b) ((1-e)*exp y+e*exp c)) :
    (V+p)*loss x G + (V-p)*loss y G ≤ (1-d)*U*φ x + d*F*φ b + ((1-e)*V*φ y + e*H*φ c) := by
  have hv₀ := hp.trans hv
  have hu₀ := (add_nonneg hv₀ hp).trans hu
  have h := common hx hxG hyG hG
  rcases max_choice ((1-d)*exp x+d*exp b) ((1-e)*exp y+e*exp c) with r|r
  · have hl : 0 ≤ loss y G := by unfold loss; positivity
    have h₁ := weighted_phi hd hd' hu₀ hf (hmax.trans r)
    have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr he') hv₀) (φ_nn y)
    have h₃ := mul_nonneg (mul_nonneg he (hv₀.trans hh)) (φ_nn c)
    linarith only [h₁,h₂,h₃,mul_le_mul_of_nonneg_left h (add_nonneg hv₀ hp),
      mul_le_mul_of_nonneg_right hu (φ_nn G),mul_nonneg hp hl]
  · have h₁ := weighted_phi he he' hv₀ hh (hmax.trans r)
    have h₂ := mul_nonneg (mul_nonneg (sub_nonneg.mpr hd') hu₀) (φ_nn x)
    have h₃ := mul_le_mul_of_nonneg_left (cross_phi hs (hx.trans hxG) hb)
      (mul_nonneg hd (hu₀.trans hf))
    have h₄ := mul_le_mul_of_nonneg_right hc (div_nonneg (sq_nonneg G) (by norm_num : (0:ℝ) ≤ 2))
    linarith only [h₁,h₂,h₃,h₄,mul_le_mul_of_nonneg_left h (sub_nonneg.mpr hv),
      mul_le_mul_of_nonneg_left (twice_loss_le hx hxG) hp]

/-- Positivity of the covariance from the four Poisson likelihood pairings.
    The weak inequalities also cover the truncated tilts in MIX.md. -/
theorem pair_ge_one {d e k l c : ℝ}
    (hd : 0 ≤ d) (hd' : d ≤ 1) (he : 0 ≤ e) (he' : e ≤ 1)
    (hk : d*k ≤ 1-d) (hl : e*l ≤ 1-e) (hc : 0 ≤ c) :
    1 ≤ (1-d)*(1-e)*exp c+(1-d)*e*exp (-l*c)+
      d*(1-e)*exp (-k*c)+d*e*exp (k*l*c) := by
  have h₁ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp c)
    (mul_nonneg (sub_nonneg.mpr hd') (sub_nonneg.mpr he'))
  have h₂ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-l*c))
    (mul_nonneg (sub_nonneg.mpr hd') he)
  have h₃ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (-k*c))
    (mul_nonneg hd (sub_nonneg.mpr he'))
  have h₄ := mul_le_mul_of_nonneg_left (Real.add_one_le_exp (k*l*c)) (mul_nonneg hd he)
  linarith only [h₁,h₂,h₃,h₄,
    mul_nonneg hc (mul_nonneg (sub_nonneg.mpr hk) (sub_nonneg.mpr hl))]

end Heat.Marks

#print axioms Heat.Marks.asymmetric
#print axioms Heat.Marks.two_colour
#print axioms Heat.Marks.hellinger
#print axioms Heat.Marks.pair_ge_one
