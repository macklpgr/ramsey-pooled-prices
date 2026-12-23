import Heat.Induction

/-! Consequences of the admissible-price criterion, with the least Ramsey
number from Overlaps.Ramsey. The base comparison is an exact certificate. -/
noncomputable section
namespace Heat
open Subthree (Setting)
open Overlaps Real Filter Finset

theorem base_change : exp (2*0.546050523) < 2.99 := by
  have h := Real.sum_range_le_log_div (x := 99/499) (by norm_num) (by norm_num) 5
  rw [show (1+(99:ℝ)/499)/(1-99/499) = 2.99/2 by norm_num,
     Real.log_div (by norm_num) (by norm_num)] at h
  norm_num [Finset.sum_range_succ] at h
  rw [← Real.lt_log_iff_exp_lt (by norm_num)]
  norm_num
  linarith only [h,Real.log_two_gt_d9]

lemma diagonal_track (n : ℕ) : Track n n (2*0.546050523*n) := by
  refine .inr ⟨1599,⟨by decide,by decide,by omega,by omega⟩,?_⟩
  unfold line offset
  rw [show (1599:ℕ)+1 = 1600 by decide,midpoint]
  push_cast
  ring

theorem growth (cover : Criterion) :
    ∃ M : ℝ, ∀ n : ℕ, (ramseyNumber n n : ℝ) ≤ exp (M+2*0.546050523*n) := by
  obtain ⟨T,hT⟩ := exists_safe cover
  refine ⟨log 2 + T,?_⟩
  intro n
  rcases le_or_gt (ramseyNumber n n) 1 with hr|hr
  · apply le_trans (show (ramseyNumber n n:ℝ) ≤ 1 by exact_mod_cast hr)
    rw [Real.one_le_exp_iff]
    linarith only [Real.log_two_gt_d9,hT.1,Nat.cast_nonneg (α := ℝ) n]
  have nf : ¬ Forces n n (ramseyNumber n n - 1) := fun h => by
    have := ramsey_le h
    omega
  rw [forces_iff] at nf
  push Not at nf
  obtain ⟨C,hC⟩ := nf
  have he : (univ : Finset (Fin (ramseyNumber n n - 1))).card = ramseyNumber n n - 1 := by
    rw [card_univ,Fintype.card_fin]
  have hw : (univ : Finset (Fin (ramseyNumber n n - 1))).Nonempty :=
    Finset.card_pos.mp (by rw [he];omega)
  have hu := uniform_bound hT hC hw (Or.inl (diagonal_track n))
  rw [he,Nat.cast_sub hr.le,Nat.cast_one] at hu
  have h1 : 1 < (ramseyNumber n n : ℝ) := by exact_mod_cast hr
  apply le_trans (show (ramseyNumber n n : ℝ) ≤ 2*(ramseyNumber n n-1:ℝ) by
    have h2 : 2 ≤ (ramseyNumber n n:ℝ) := by exact_mod_cast hr
    linarith)
  rw [← Real.log_le_iff_le_exp (by linarith), Real.log_mul (by norm_num) (by linarith)]
  linarith only [hu]

theorem any_base (cover : Criterion) {b : ℝ} (hb : exp (2*0.546050523) < b) :
    ∀ᶠ n : ℕ in atTop, (ramseyNumber n n : ℝ) < b^n := by
  obtain ⟨M,hM⟩ := growth cover
  have hp := (exp_pos _).trans hb
  rw [← Real.lt_log_iff_exp_lt hp] at hb
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_gt_atTop (M/(log b-2*0.546050523)))] with n hn
  apply (hM n).trans_lt
  rw [← Real.lt_log_iff_exp_lt (pow_pos hp _),log_pow]
  linarith only [(div_lt_iff₀ (sub_pos.mpr hb)).mp hn]

theorem root_bound (cover : Criterion) :
    limsup (fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))) atTop ≤
      exp (2*0.546050523) := by
  let f := fun n : ℕ => (ramseyNumber n n : ℝ) ^ (1/(n:ℝ))
  have h (b : ℝ) (hb : exp (2*0.546050523) < b) : ∀ᶠ n : ℕ in atTop, f n < b := by
    filter_upwards [any_base cover hb,eventually_gt_atTop 0] with n hn hn'
    have hn'' : 0 < (n:ℝ) := by exact_mod_cast hn'
    apply (Real.rpow_lt_rpow (Nat.cast_nonneg _) hn (one_div_pos.mpr hn'')).trans_eq
    rw [← Real.rpow_natCast_mul ((exp_pos _).trans hb).le, mul_one_div_cancel hn''.ne',
      Real.rpow_one]
  exact (limsup_le_iff (isCoboundedUnder_le_of_le atTop (f := f)
    (x := 0) fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _)
    ⟨2.99,(h _ base_change).mono fun _ hx => hx.le⟩).mpr h

theorem diagonal (cover : Criterion) :
    ∃ N : ℕ, ∀ n : ℕ, N ≤ n → (ramseyNumber n n : ℝ) < (2.99:ℝ)^n ∧
      ramseyNumber n n < 3^n := by
  apply eventually_atTop.mp
  filter_upwards [any_base cover base_change] with n hn
  refine ⟨hn,?_⟩
  exact_mod_cast hn.trans_le (pow_le_pow_left₀ (by norm_num) (by norm_num : (2.99:ℝ) ≤ 3) n)

end Heat
