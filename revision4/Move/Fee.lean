import Subthree.EntropyCharge
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-! The ordinary fee under a decrease of density. -/
noncomputable section
namespace Move
open Subthree Subthree.Numeric Real Set

lemma slope_shrink {e d t : ℝ} (he : 0 < e) (hd : e ≤ d) (hu : d ≤ 1)
    (ht : 0 ≤ t) (ht' : t < 1) :
    e/d*(log (ratio e t)-log (1-t)) ≤ log (ratio d t)-log (1-t) := by
  have hdp := he.trans_le hd
  have h1 := sub_pos.mpr ht'
  have hre := ratio_pos he (hd.trans hu) ht
  have hrd := ratio_pos hdp hu ht
  have hq : 0 ≤ e/d := (div_pos he hdp).le
  have hq' : 0 ≤ 1-e/d := sub_nonneg.mpr ((div_le_one hdp).mpr hd)
  have h := strictConcaveOn_log_Ioi.concaveOn.2 (Set.mem_Ioi.mpr (div_pos hre h1))
    (Set.mem_Ioi.mpr (zero_lt_one (α := ℝ))) hq hq' (by ring)
  simp only [smul_eq_mul,log_one,mul_zero,add_zero,mul_one] at h
  have hh : e/d*(ratio e t/(1-t))+(1-e/d) = ratio d t/(1-t) := by
    unfold ratio
    field_simp
    ring
  rwa [hh,log_div hre.ne' h1.ne',log_div hrd.ne' h1.ne'] at h

lemma J_deriv {d t : ℝ} (hd : 0 < d) (hu : d ≤ 1) (ht : 0 ≤ t) (ht' : t < 1) :
    HasDerivAt (J d) ((1-d)*(log (ratio d t)-log (1-t))) t := by
  have h1 := sub_pos.mpr ht'
  have hr := ratio_pos hd hu ht
  have a : HasDerivAt (fun x : ℝ => d+(1-d)*x) (1-d) t := by
    simpa using ((hasDerivAt_id t).const_mul (1-d)).const_add d
  have b : HasDerivAt (fun x : ℝ => 1+x*(1-d)/d) ((1-d)/d) t := by
    simpa using (((hasDerivAt_id t).mul_const (1-d)).div_const d).const_add 1
  have c : HasDerivAt (fun x : ℝ => 1-x) (-1) t := (hasDerivAt_id t).const_sub 1
  have h := (a.mul (b.log hr.ne')).add ((c.const_mul (1-d)).mul (c.log h1.ne'))
  refine h.congr_deriv ?_
  change (1-d)*log (ratio d t)+(d+(1-d)*t)*((1-d)/d/ratio d t)+
    ((1-d)*(-1)*log (1-t)+(1-d)*(1-t)*(-1/(1-t))) = _
  rw [← ratio_id hd]
  field_simp
  ring

theorem J_shrink {e d t : ℝ} (he : 0 < e) (hd : e ≤ d) (hu : d ≤ 1) (he' : e < 1)
    (ht : 0 ≤ t) (ht' : t < 1) : e*(1-d)/(d*(1-e))*J e t ≤ J d t := by
  have hdp := he.trans_le hd
  have h1e : 0 < 1-e := sub_pos.mpr he'
  let a := e*(1-d)/(d*(1-e))
  let g := fun x => J d x-a*J e x
  have dg (x : ℝ) (hx : x ∈ Icc 0 t) : HasDerivAt g
      ((1-d)*(log (ratio d x)-log (1-x))-a*((1-e)*(log (ratio e x)-log (1-x)))) x :=
    (J_deriv hdp hu hx.1 (hx.2.trans_lt ht')).sub
      ((J_deriv he he'.le hx.1 (hx.2.trans_lt ht')).const_mul a)
  have hm : MonotoneOn g (Icc 0 t) := by
    apply monotoneOn_of_deriv_nonneg (convex_Icc 0 t)
      (fun y hy => (dg y hy).continuousAt.continuousWithinAt)
      (fun y hy => (dg y (interior_subset hy)).differentiableAt.differentiableWithinAt)
    intro y hy
    have hy := interior_subset hy
    rw [(dg y hy).deriv]
    have h := mul_le_mul_of_nonneg_left (slope_shrink he hd hu hy.1 (hy.2.trans_lt ht'))
      (sub_nonneg.mpr hu)
    have hh : a*((1-e)*(log (ratio e y)-log (1-y))) =
        (1-d)*(e/d*(log (ratio e y)-log (1-y))) := by
      unfold a
      field_simp
    rw [hh]
    exact sub_nonneg.mpr h
  have h0 : g 0 = 0 := by simp [g,J]
  have h := hm (left_mem_Icc.mpr ht) (right_mem_Icc.mpr ht) ht
  rw [h0] at h
  exact sub_nonneg.mp h

#print axioms J_shrink
end Move
