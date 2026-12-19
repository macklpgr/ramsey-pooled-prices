lemma log100_tight : log (100:ℝ) < 4.605170187 := by
  have h := Real.log_div_le_sum_range_add (x := 9/41) (by norm_num) (by norm_num) 10
  have t := Real.log_div_le_sum_range_add (x := 1/3) (by norm_num) (by norm_num) 13
  rw [show (1+(9:ℝ)/41)/(1-9/41) = 100/2^6 by norm_num,
    Real.log_div (by norm_num) (by norm_num), Real.log_pow] at h
  rw [show (1+(1:ℝ)/3)/(1-1/3) = 2 by norm_num] at t
  norm_num [Finset.sum_range_succ] at h t
  linarith only [h,t]
