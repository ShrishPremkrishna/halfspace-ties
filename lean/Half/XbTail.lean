import Half.XbGrid

/-! # Truncation on the ordinary cube -/

namespace Halfspace.X
open Real Finset
noncomputable section
variable {n : ℕ} {v : Fin n → ℝ} {s : ℝ}

lemma exp_lin_le (v : Fin n → ℝ) :
    Ex (fun x => exp (lin v x)) ≤ exp (dot v v / 2) := by
  simp only [lin, exp_sum, dot_self_eq, sum_div]
  rw [Ex_prod (fun i b => exp (v i * sg b))]
  simp only [sg, Bool.false_eq_true, ite_true, ite_false, mul_one, mul_neg, ← Real.cosh_eq]
  exact prod_le_prod₀ (fun _ _ => (cosh_pos _).le) fun _ _ => cosh_le_exp_half_sq _

lemma exp_abs_le (hv : dot v v ≤ 1) :
    Ex (fun x => exp (6 * |lin v x|)) ≤ 2 * exp 18 := by
  have h (c : ℝ) (hc : c^2 = 36) : Ex (fun x => exp (c * lin v x)) ≤ exp 18 := by
    have hh := exp_lin_le (c • v)
    simp only [lin_smul, dot_smul_left, dot_smul_right, ← mul_assoc, ← sq, hc] at hh
    exact hh.trans (exp_le_exp.mpr (by linarith))
  rw [two_mul]
  refine le_trans ?_ (add_le_add (h 6 (by norm_num)) (h (-6) (by norm_num)))
  rw [← Ex_add]
  refine Ex_mono fun x => ?_
  rcases abs_choice (lin v x) with he | he <;> rw [he]
  · exact le_add_of_nonneg_right (exp_pos _).le
  · rw [mul_neg, neg_mul]; exact le_add_of_nonneg_left (exp_pos _).le

lemma tail_point (hs : 0 < s) (hs' : s ≤ 3.2) (y : ℝ) :
    (if 22 < |s*y| then (s*y)^2 else 0) ≤ s * (205 * exp (-41) * exp (6*|y|)) := by
  split_ifs with h
  · rw [abs_mul, abs_of_pos hs] at h
    have hy : 6.875 ≤ |y| := by nlinarith [abs_nonneg y]
    have he : |y| / 8 ≤ exp (3*|y| - 20.5) := by linarith [add_one_le_exp (3*|y| - 20.5)]
    have hh := pow_le_pow_left₀ (by positivity) he 2
    rw [div_pow, sq_abs, ← exp_natCast_mul, show (↑(2:ℕ):ℝ) * (3*|y| - 20.5) = -41 + 6*|y| by push_cast; ring, exp_add] at hh
    rw [mul_pow, sq s, mul_assoc]
    apply mul_le_mul_of_nonneg_left _ hs.le
    nlinarith [mul_le_mul_of_nonneg_right hs' (sq_nonneg y), mul_pos (exp_pos (-41)) (exp_pos (6*|y|))]
  · positivity

lemma tail_mean (hv : dot v v ≤ 1) (hs : 0 < s) (hs' : s ≤ 3.2) (p : Fin 2) :
    Ex (fun x => H p (s * lin v x)) ≤ s * (Ex (fun x => rescale s (total p) (lin v x)) + 1/10^7) := by
  have ht : 205 * exp (-41) * (2*exp 18) ≤ 1/10^7 := by
    rw [show 205 * exp (-41) * (2*exp 18) = 410 * exp (-23) by
      rw [show (-23:ℝ) = -41 + 18 by norm_num, exp_add]; ring, exp_neg, ← div_eq_mul_inv, div_le_iff₀ (exp_pos _)]
    have h := pow_le_pow_left₀ (show (0:ℝ) ≤ 2.7 by norm_num) (show (2.7:ℝ) ≤ exp 1 by linarith [exp_one_gt_d9]) 23
    rw [← exp_natCast_mul, show (↑(23:ℕ):ℝ)*1 = 23 by norm_num] at h
    linarith
  refine (Ex_mono fun x => (total_lower p (s*lin v x)).trans (add_le_add le_rfl (tail_point hs hs' _))).trans ?_
  rw [Ex_add, Ex_mul_left, Ex_mul_left, mul_add]
  apply add_le_add
  · simp only [rescale, Ex_div, mul_div_cancel₀ _ hs.ne', le_refl]
  · exact mul_le_mul_of_nonneg_left ((mul_le_mul_of_nonneg_left (exp_abs_le hv) (by positivity)).trans ht) hs.le

end
end Halfspace.X
