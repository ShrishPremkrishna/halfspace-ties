import Half.CaseI

/-! # A comparison in two directions

Test the sign against any direction between the form and the residual.
The inequality already holds at each point, so no optimization of the
two cases of the projection bound is needed.
-/

namespace Halfspace.Y
open Real Finset

lemma pair_point {α τ r t : ℝ} (ht : 0 ≤ t) (hτ : 0 < τ)
    (hc : r * τ ≤ α * t) (D T : ℝ) (hne : α*D + τ*T ≠ 0) :
    r * |D| + t * (Real.sign D * T + |T| * (if D = 0 then 1 else 0)) ≤
      Real.sign (α*D + τ*T) * (r*D + t*T) := by
  have h (x y : ℝ) (hx : 0 ≤ x) (hy : α*x + τ*y ≤ 0) : r*x + t*y ≤ 0 := by
    apply nonpos_of_mul_nonpos_left _ hτ
    linarith [mul_le_mul_of_nonneg_right hc hx, mul_nonpos_of_nonneg_of_nonpos ht hy]
  rcases lt_trichotomy D 0 with hd | hd | hd
  · simp only [Real.sign_of_neg hd, abs_of_neg hd, ite_eq_right hd.ne, mul_zero, add_zero]
    rcases lt_or_gt_of_ne hne with hh | hh
    · rw [Real.sign_of_neg hh]; exact le_of_eq (by ring)
    · rw [Real.sign_of_pos hh]; linarith [h (-D) (-T) (by linarith) (by linarith)]
  · subst D; simp only [abs_zero, mul_zero, Real.sign_zero, zero_mul, zero_add, ite_true, mul_one,
      sign_smul hτ, mul_left_comm (Real.sign T) t, sign_mul_self']
    exact le_rfl
  · simp only [Real.sign_of_pos hd, abs_of_pos hd, ite_eq_right hd.ne', mul_zero, add_zero]
    rcases lt_or_gt_of_ne hne with hh | hh
    · rw [Real.sign_of_neg hh]; linarith [h D T hd.le hh.le]
    · rw [Real.sign_of_pos hh]; exact le_of_eq (by ring)

lemma trial_order {α τ r t : ℝ} (ha : 0 ≤ α) (ht : 0 ≤ t) (hr : 0 ≤ r)
    (he : α^2 + τ^2 = 1) (hu : r^2 + t^2 = 1) (hl : r ≤ α) : r*τ ≤ α*t := by
  apply (abs_le_of_sq_le_sq' _ (mul_nonneg ha ht)).2
  rw [mul_pow, mul_pow]
  have h := pow_le_pow_left₀ hr hl 2
  linarith [congrArg (fun x => r^2*x) he, congrArg (fun x => α^2*x) hu]

end Halfspace.Y
